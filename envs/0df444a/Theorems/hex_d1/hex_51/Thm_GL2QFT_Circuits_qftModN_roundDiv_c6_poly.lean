-- Prove2me | Theorems.hex_d1.hex_51.Thm_GL2QFT_Circuits_qftModN_roundDiv_c6_poly
-- name    : GL2QFT.Circuits.qftModN_roundDiv_c6_poly
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T22:01:00.634353+00:00
-- url     : https://prove2.me/theorems/d1518e73-15f4-574a-a124-9b71fbc8059c
-- title:
--   Polynomial-time reversible rounded division-by-2^t XOR circuit for QFT_N
-- statement:
--   For integers $1 \le N \le 2^W$ and precision parameter $k$, a polynomial-time TM2 machine generates a Clifford+T reversible circuit $c_6$ of length $O((W + k)^{12})$ over $n = O((W + k)^2)$ wires with zero-initialized ancillas above $s_0 = 4W + 2k + 12$, implementing the rounded division-by-$2^t$ XOR map
--   $$q_i \longmapsto q_i \oplus \operatorname{bit}_i\!\left(\left\lfloor \frac{y \cdot N + 2^{t-1}}{2^t} \right\rfloor \bmod 2^W\right) \qquad (i < W),$$
--   where $y$ is the $t$-bit integer in register $[2W, 2W + t)$.
--
--   This isolates the constant multiplication and rounded bit-shift step of `qftModN_post_arith_poly` for modular compilation.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem qftModN_roundDiv_c6_poly :
    ∃ (f : Str → Str) (C : ℕ), PolyTimeComputable f ∧
      ∀ (W k N : ℕ), 1 ≤ N → N ≤ 2 ^ W →
        let t := 2 * W + 2 * k + 12
        let s₀ := 4 * W + 2 * k + 12
        let n := s₀ + 30 * (4 * W + 2 * k + 20) ^ 2 + W + 102
        let regVal (q : Qubits n) (off len : ℕ) : ℕ :=
          ∑ i ∈ Finset.range len, if h : off + i < n then (if q ⟨off + i, h⟩ then 2 ^ i else 0) else 0
        ∃ (c6 : List (Instr n)),
          f (encNat W ++ encNat k ++ LocalHamiltonian.encBin N) = encNat n ++ encCirc [c6] ∧
          c6.length ≤ C * (W + k + C) ^ 12 ∧
          (∀ q : Qubits n, (∀ i : Fin n, s₀ ≤ i.val → q i = false) →
            act (circUnitary c6) (ket q) = ket (fun i : Fin n =>
              if i.val < W then
                Bool.xor (q i) (Nat.testBit ((regVal q (2 * W) t * N + 2 ^ (t - 1)) / 2 ^ t % 2 ^ W) i.val)
              else q i)) := by sorry

end Circuits
end GL2QFT
