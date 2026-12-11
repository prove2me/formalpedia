-- Prove2me | Theorems.hex_9c.hex_67.Thm_QAlgorithms_OptimalQLSPPaper_hermitian_reduction
-- name    : QAlgorithms.OptimalQLSPPaper.hermitian_reduction
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:20.250233+00:00
-- url     : https://prove2.me/theorems/9c6712a7-e8a5-528c-885c-12a62a865924
-- title:
--   Hermitian reduction (§2, [HHL09])
-- statement:
--   For all $d,\kappa,\epsilon$, the query complexity of the general QLSP is at most a constant times its complexity restricted to Hermitian instances.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, §2, first paragraph.
--
--   **Differences from the source.** The paper invokes the standard Hermitian embedding without proof; this milestone makes the reduction explicit in the frozen model (oracles for the dilation are simulated from the oracles for $A$ and $A^\dagger$).
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem hermitian_reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (hd : 1 ≤ d) (kappa eps : ℝ) (hkappa : 1 ≤ kappa)
      (heps : 0 < eps ∧ eps < 1),
      OptimalQLSP.queryComplexity d hd kappa eps hkappa heps ≤
        ENNReal.ofReal C * hermitianQueryComplexity d kappa eps := by
  sorry

end QAlgorithms.OptimalQLSPPaper
