-- Prove2me | Theorems.hex_c5.hex_50.Thm_NetworkEquilibriumCLS_LinearNash_phi_decode_correct
-- name    : NetworkEquilibriumCLS.LinearNash.phi_decode_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:22:49.264171+00:00
-- url     : https://prove2.me/theorems/c550fb9d-5de6-45df-ae31-b0f661eced81
-- title:
--   Two-way decoding of KKT points of $\Phi$ (Theorem 4.5)
-- statement:
--   Let $m,n\ge1$, $p$ a rational quadratic on $[0,1]^m$, $h$ an integer bilinear polynomial on $n$ bits, and $z$ a rational exact KKT point of the bilinear quadratic $\Phi$ of Section 4.1 (`phiQuadratic p h`). Let `bilinearDecode` read the control averages $\bar s_q$ from $z$.
--
--   1. **Fractional case.** If some block has $0<\bar s_q<1$, the decoder returns the averaged copy $w=((x_{q,i}+y_{q,i})/2)_{i\le m}$ of the first such block, and $w$ is an exact KKT point of $p$.
--   2. **Boolean case.** Otherwise every $\bar s_q\in\{0,1\}$, the decoder returns the bits $b_q=[\bar s_q=1]$, and $b$ is a local minimum of $h$ under single-bit flips.
--
--   This combines Lemma 4.3 (fractional case), Lemma 4.4 (Boolean case) and the normalization of Section 2.1, and is the correctness of the decoder in the proof of Theorem 4.5.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Lemmas 4.3, 4.4 (pp.12-13) and proof of Theorem 4.5 (p.14)

import Mathlib
import Definitions.hex_3e.hex_d2.Def_NetworkEquilibriumCLS_LinearNash_BilinearPotential
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

namespace NetworkEquilibriumCLS.LinearNash

theorem phi_decode_correct : ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (p : Quadratic m) (h : BooleanPolynomial n) (z : Fin (n * (2 * m + 2)) → ℚ),
      QuadraticKKT (phiQuadratic p h) (fun k => (z k : ℝ)) →
      (∀ w, bilinearDecode m (List.ofFn z) = .inl w →
        ∃ w' : Fin m → ℚ, List.ofFn w' = w ∧ QuadraticKKT p (fun i => (w' i : ℝ))) ∧
      (∀ b, bilinearDecode m (List.ofFn z) = .inr b →
        ∃ b' : Fin n → Bool, List.ofFn b' = b ∧ BooleanLocalMin h (fun q => if b' q then 1 else 0)) := by sorry

end NetworkEquilibriumCLS.LinearNash
