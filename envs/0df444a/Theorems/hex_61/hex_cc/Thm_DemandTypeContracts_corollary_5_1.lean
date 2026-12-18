-- Prove2me | Theorems.hex_61.hex_cc.Thm_DemandTypeContracts_corollary_5_1
-- name    : DemandTypeContracts.corollary_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:33.06049+00:00
-- url     : https://prove2.me/theorems/61cc8c37-da86-51f2-a624-f6889fa084bd
-- title:
--   Corollary 5.1 — value-oracle demand for constant Delta (corrected: monotone GSC+ and GSC)
-- statement:
--   For each fixed positive Delta there is one uniform program of the unit-cost real-RAM with a value oracle that answers demand queries for Delta-substitutes within a polynomial in n number of steps. Every monotone GSC+ function and every monotone GSC function is 2-substitutes.
--
--   Differences from the source:
--   - encoding: polynomial-time computation with value-oracle access → one uniform program of an explicit unit-cost real-RAM with a value oracle; reason: the paper leaves the machine model implicit
--   - correction: GSC+ and GSC are subclasses of 2-substitutes → every monotone GSC+ (GSC) function is 2-substitutes; reason: Definitions 2.1–2.3 quantify over prices p ≥ 0 only, and the paper states on p. 7 that it focuses on monotone set functions; without monotonicity the printed claim is false (DISPROOF.md); counterexample: n = 3, f(∅) = 10 and f(S) = 0 otherwise: at every p ≥ 0 only ∅ is demanded, so f is GSC and GSC+, but at p = (−10/3,−10/3,−10/3) exactly ∅ and [3] are demanded, so (1,1,1) ∈ V(f), and raising p1 from a price where only [3] is demanded makes the demand jump to ∅, three items at once
-- source:
--   arXiv:2604.15125v1, Corollary 5.1, p. 18

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Corollary 5.1, p. 18. The containments of GSC+ and GSC in
2-substitutes are stated for the paper's monotone set functions (p. 7). -/
theorem corollary_5_1 :
    (∀ Delta : ℕ, 0 < Delta →
      ∃ P : Program, IsPolyTimeDemandAlgorithm (deltaSubstitutesClass Delta) P) ∧
    (∀ n, 0 < n → ∀ f : Valuation n,
      MonotoneValuation f → IsGSCPlus f → IsDeltaSubstitutes 2 f) ∧
    (∀ n, 0 < n → ∀ f : Valuation n,
      MonotoneValuation f → IsGSC f → IsDeltaSubstitutes 2 f) := by sorry

end DemandTypeContracts
