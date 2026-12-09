-- Prove2me | Theorems.hex_66.hex_37.Thm_DupuisDecoupling_Locking_lemma_6_5
-- name    : DupuisDecoupling.Locking.lemma_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:03.889136+00:00
-- url     : https://prove2.me/theorems/6637cc61-1f81-5b9e-b595-bd1c9a9849d0
-- title:
--   Lemma 6.5 (corrected: rate $k\ln k-k+1$ and $k\ge1$) — sampling a complete measurement fails to give an $(n,k)$-quasi-measurement with probability at most $2|C|e^{-n(k\ln k-k+1)/|C|}$
-- statement:
--   Let $\mathcal M^{C\to X}(\sigma)=\sum_x\alpha_x|x\rangle\langle\psi_x|\sigma|\psi_x\rangle\langle x|$ be a complete measurement ($\alpha_x\ge0$, unit $\psi_x$, $\sum_x\alpha_x|\psi_x\rangle\langle\psi_x|=I$), and let $Y$ take the value $|\psi_x\rangle\langle\psi_x|$ with probability $\alpha_x\langle\psi_x|\pi|\psi_x\rangle=\alpha_x/|C|$. Let $k\ge1$. Then $n$ i.i.d. copies $Y_1,\dots,Y_n$ of $Y$ fail to be an $(n,k)$-quasi-measurement, i.e. $\frac{|C|}{n}\sum_jY_j\not\le kI$, with probability at most
--   $$2|C|\,e^{-n(k\ln k-k+1)/|C|}.$$
--
--   Differences from the source:
--   - correction: probability at most 2|C| e^{−n(k−1)²/|C| 2 ln 2} → at most 2|C| e^{−n(k ln k − k + 1)/|C|}; reason: false as printed: for |C| = 100, the computational-basis measurement (α_x = 1), k = 2 and n = 5000, the failure probability is at least Pr{Bin(5000, 1/100) > 100} ≈ 1.2·10⁻¹⁰, above the printed 200 e^{−5000/(200 ln 2)} ≈ 4.3·10⁻¹⁴. The printed rate comes from Lemma I.8, which is itself false (see Lemma I.8). The corrected rate is the matrix Chernoff bound (Tropp 2012, Theorem 1.1) for Z_j = |C|Y_j, 𝔼Z_j = I, Z_j ⩽ |C|I, which gives |C| e^{−n(k ln k − k + 1)/|C|}
--   - correction: k with no stated range → k ⩾ 1; reason: false for k < 1 and C nonempty: Tr[(|C|/n) Σ_j Y_j] = |C| > k|C|, so failure has probability 1 for n ⩾ 1, while 2|C|e^{−n(k−1)²/(2|C| ln 2)} → 0; the proof applies Lemma I.8 with η = k − 1 > 0
--   - encoding: the probability over n i.i.d. copies of Y → the sum over outcome sequences (x_1, …, x_n) ∈ Xⁿ that fail of ∏_j α_{x_j}/|C|; reason: Y_j = ψ_{x_j} with the x_j i.i.d. of law α_x/|C|; same probability
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 6.5, p. 95

import Mathlib
import Definitions.hex_c0.hex_4a.Def_DupuisDecoupling_Locking_Basic

open Matrix
open scoped ComplexOrder

set_option autoImplicit false

namespace DupuisDecoupling.Locking

open Classical in
/-- **Lemma 6.5** (p. 95), corrected: rate `k ln k − k + 1` in place of `(k − 1)²/(2 ln 2)`, and
`k ⩾ 1`. Let `M^{C→X}(σ) = Σ_x α_x |x⟩⟨ψ_x|σ|ψ_x⟩⟨x|` be a complete measurement, and let `Y` take
the value `|ψ_x⟩⟨ψ_x|` with probability `α_x/|C|`. For `k ⩾ 1`, the probability that `n` i.i.d.
copies `Y_1 = ψ_{x_1}, …, Y_n = ψ_{x_n}` fail to be an `(n, k)`-quasi-measurement is at most
`2|C| e^{−n(k ln k − k + 1)/|C|}`. The probability is the sum, over the outcome sequences
`(x_1, …, x_n)` that fail, of `∏_j α_{x_j}/|C|`. -/
theorem lemma_6_5 {C X : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
    (α : X → ℝ) (ψ : X → C → ℂ) (hM : IsCompleteMeasurement α ψ) (n : ℕ) (k : ℝ)
    (hk : 1 ≤ k) :
    ∑ xs ∈ Finset.univ.filter
        (fun xs : Fin n → X => ¬ IsQuasiMeasurement k (fun j => ψ (xs j))),
      ∏ j, α (xs j) / (Fintype.card C : ℝ)
      ≤ 2 * (Fintype.card C : ℝ) *
          Real.exp (-((n : ℝ) * (k * Real.log k - k + 1)) / (Fintype.card C : ℝ)) := by sorry

end DupuisDecoupling.Locking
