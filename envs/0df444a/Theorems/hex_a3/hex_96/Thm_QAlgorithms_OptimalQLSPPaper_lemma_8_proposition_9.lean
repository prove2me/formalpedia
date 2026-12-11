-- Prove2me | Theorems.hex_a3.hex_96.Thm_QAlgorithms_OptimalQLSPPaper_lemma_8_proposition_9
-- name    : QAlgorithms.OptimalQLSPPaper.lemma_8_proposition_9
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T22:47:06.631322+00:00
-- url     : https://prove2.me/theorems/a3960320-7d61-5c0c-9c09-d71fbeca13c1
-- title:
--   Lemma 8 and Proposition 9 — the rescaled matrix $M$
-- statement:
--   Under the hypotheses of Proposition 7: $\|QT\|\le\sqrt2$; $M$ is a contraction, invertible, with $\|M^{-1}\|\le5\kappa\sqrt d$; the bottom-right block of $M^{-1}$ is $\sqrt d\,A^{-1}$; and for every $b\ne0$ the vector $v=M^{-1}(0;b)$ has bottom component $\sqrt d\,A^{-1}b$ carrying at least a third of $\|v\|^2$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Lemma 8, Prop. 9, Eq. (37), Thm. 5 items 1–3, §2.4–2.5.
--
--   **Differences from the source.** Eq. (37) is printed as an equality; the exact recovery probability is $\|u\|^2/(\|QTu\|^2+\|u\|^2)$, and the Lean states the bound $\ge1/3$ that the proof uses.
--
--   **Proof uses.** Proposition 7.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_02.hex_8f.Def_QAlgorithms_OptimalQLSPPaper_EnlargedSystem

open scoped Matrix ComplexConjugate

namespace QAlgorithms.OptimalQLSPPaper

theorem lemma_8_proposition_9 (N d : ℕ) (hN : 0 < N) (hd : 1 ≤ d)
    (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) (kappa : ℝ)
    (hH : A.IsHermitian) (hA : IsUnit A) (hν : IsLocationFunction A ν)
    (h1 : specNorm A ≤ 1) (hk : specNorm A⁻¹ ≤ kappa) :
    specNorm (enlQ d A * enlT ν) ≤ Real.sqrt 2 ∧
    specNorm (enlM A ν) ≤ 1 ∧
    IsUnit (enlM A ν) ∧
    specNorm (enlM A ν)⁻¹ ≤ 5 * kappa * Real.sqrt d ∧
    (enlM A ν)⁻¹.toBlocks₂₂ = (Real.sqrt d : ℂ) • A⁻¹ ∧
    ∀ b : Fin N → ℂ, b ≠ 0 →
      let v := (enlM A ν)⁻¹ *ᵥ Sum.elim (0 : Fin N × Fin N → ℂ) b
      (∀ i, v (Sum.inr i) = (Real.sqrt d : ℂ) * (A⁻¹ *ᵥ b) i) ∧
      (1 / 3 : ℝ) * ∑ p, ‖v p‖ ^ 2 ≤ ∑ i, ‖v (Sum.inr i)‖ ^ 2 := by
  sorry

end QAlgorithms.OptimalQLSPPaper
