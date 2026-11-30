-- Prove2me | Theorems.hex_aa.hex_36.Thm_GL2QFT_Circuits_qftModN_post_arith_poly
-- name    : GL2QFT.Circuits.qftModN_post_arith_poly
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T20:36:44.945169+00:00
-- url     : https://prove2.me/theorems/aa36334c-09be-5cd6-a154-3aed5d2a4d81
-- title:
--   Polynomial-time reversible post-phase modular arithmetic circuits for QFT_N
-- statement:
--   For $1 \le N \le 2^W$ and precision parameter $k$, a polynomial-time TM2 machine generates Clifford+T reversible circuits $c_4, c_6, c_8, c_{10}$ implementing modular subtraction, rounded division-by-$2^t$ XOR recovery, modular addition, and register swap over $n = O((W + k)^2)$ wires with zeroed ancillas.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem qftModN_post_arith_poly :
    ∃ (f : Str → Str) (C : ℕ), PolyTimeComputable f ∧
      ∀ (W k N : ℕ), 1 ≤ N → N ≤ 2 ^ W →
        let t := 2 * W + 2 * k + 12
        let s₀ := 4 * W + 2 * k + 12
        let n := s₀ + 30 * (4 * W + 2 * k + 20) ^ 2 + W + 102
        let regVal (q : Qubits n) (off len : ℕ) : ℕ :=
          ∑ i ∈ Finset.range len, if h : off + i < n then (if q ⟨off + i, h⟩ then 2 ^ i else 0) else 0
        ∃ (c4 c6 c8 c10 : List (Instr n)),
          f (encNat W ++ encNat k ++ LocalHamiltonian.encBin N) = encNat n ++ encCirc [c4, c6, c8, c10] ∧
          c4.length ≤ C * (W + k + C) ^ 12 ∧
          c6.length ≤ C * (W + k + C) ^ 12 ∧
          c8.length ≤ C * (W + k + C) ^ 12 ∧
          c10.length ≤ C * (W + k + C) ^ 12 ∧
          (∀ q : Qubits n, (∀ i : Fin n, s₀ ≤ i.val → q i = false) →
            regVal q W W < N →
            act (circUnitary c4) (ket q) = ket (fun i : Fin n =>
              if W ≤ i.val ∧ i.val < 2 * W then
                Nat.testBit ((regVal q W W + (N - regVal q (2 * W) t % N)) % N) (i.val - W)
              else q i) ∧
            act (circUnitary c8) (ket q) = ket (fun i : Fin n =>
              if W ≤ i.val ∧ i.val < 2 * W then
                Nat.testBit ((regVal q W W + regVal q (2 * W) t % N) % N) (i.val - W)
              else q i)) ∧
          (∀ q : Qubits n, (∀ i : Fin n, s₀ ≤ i.val → q i = false) →
            act (circUnitary c6) (ket q) = ket (fun i : Fin n =>
              if i.val < W then
                Bool.xor (q i) (Nat.testBit ((regVal q (2 * W) t * N + 2 ^ (t - 1)) / 2 ^ t % 2 ^ W) i.val)
              else q i) ∧
            act (circUnitary c10) (ket q) = ket (fun i : Fin n =>
              if h1 : i.val < W then q ⟨i.val + W, by omega⟩
              else if h2 : W ≤ i.val ∧ i.val < 2 * W then q ⟨i.val - W, by omega⟩
              else q i)) := by sorry

end Circuits
end GL2QFT
