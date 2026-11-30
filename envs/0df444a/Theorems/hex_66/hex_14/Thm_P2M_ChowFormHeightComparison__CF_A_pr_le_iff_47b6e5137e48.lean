-- Prove2me | Theorems.hex_66.hex_14.Thm_P2M_ChowFormHeightComparison__CF_A_pr_le_iff_47b6e5137e48
-- name    : P2M_ChowFormHeightComparison__CF_A_pr_le_iff_47b6e5137e48
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:32:57.730998+00:00
-- url     : https://prove2.me/theorems/6614d49f-4d72-450c-89e7-7e0b5fe1bd03
-- title:
--   P2 M Chow Form Height Comparison  CF A pr le iff 47b6e5137e48: P2 M Chow Form Height Comparison  CF A pr le iff 47b6e5137e48
-- statement:
--   The P2 M Chow Form Height Comparison  CF A pr le iff 47b6e5137e48 construction uses the P2 M Chow Form Height Comparison  CF A pr le iff 47b6e5137e48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L100-L104

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}

theorem P2M_ChowFormHeightComparison__CF_A_pr_le_iff_47b6e5137e48 (hs : Function.Surjective (eval₂Hom c t)) (hk : t k = 1) {q q' : Ideal A} :
    pr c t q ≤ pr c t q' ↔ q ≤ q' := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«pr_le_iff» := P2M_ChowFormHeightComparison__CF_A_pr_le_iff_47b6e5137e48
