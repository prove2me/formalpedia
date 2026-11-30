-- Prove2me | Theorems.hex_cd.hex_b4.Thm_P2M_ChowFormHeightComparison__CF_A_isHomog_pr_f85c33c676f8
-- name    : P2M_ChowFormHeightComparison__CF_A_isHomog_pr_f85c33c676f8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:49:48.679284+00:00
-- url     : https://prove2.me/theorems/cdb4149c-e2ba-53eb-90dd-91063c8562a2
-- title:
--   P2 M Chow Form Height Comparison  CF A is Homog pr f85c33c676f8: P2 M Chow Form Height Comparison  CF A is Homog pr f85c33c676f8
-- statement:
--   The P2 M Chow Form Height Comparison  CF A is Homog pr f85c33c676f8 construction uses the P2 M Chow Form Height Comparison  CF A is Homog pr f85c33c676f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L61-L62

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

theorem P2M_ChowFormHeightComparison__CF_A_isHomog_pr_f85c33c676f8 (q : Ideal A) : IsHomogIdeal (pr c t q) := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«isHomog_pr» := P2M_ChowFormHeightComparison__CF_A_isHomog_pr_f85c33c676f8
