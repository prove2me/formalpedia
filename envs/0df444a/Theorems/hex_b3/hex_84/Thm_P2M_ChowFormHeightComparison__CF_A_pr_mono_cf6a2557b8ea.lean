-- Prove2me | Theorems.hex_b3.hex_84.Thm_P2M_ChowFormHeightComparison__CF_A_pr_mono_cf6a2557b8ea
-- name    : P2M_ChowFormHeightComparison__CF_A_pr_mono_cf6a2557b8ea
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:52:34.8728+00:00
-- url     : https://prove2.me/theorems/b384cfae-177a-4f66-93c8-6431881561d1
-- title:
--   P2 M Chow Form Height Comparison  CF A pr mono cf6a2557b8ea: P2 M Chow Form Height Comparison  CF A pr mono cf6a2557b8ea
-- statement:
--   The P2 M Chow Form Height Comparison  CF A pr mono cf6a2557b8ea construction uses the P2 M Chow Form Height Comparison  CF A pr mono cf6a2557b8ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L68-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L68-L68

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

theorem P2M_ChowFormHeightComparison__CF_A_pr_mono_cf6a2557b8ea {q q' : Ideal A} (h : q ≤ q') : pr c t q ≤ pr c t q' := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«pr_mono» := P2M_ChowFormHeightComparison__CF_A_pr_mono_cf6a2557b8ea
