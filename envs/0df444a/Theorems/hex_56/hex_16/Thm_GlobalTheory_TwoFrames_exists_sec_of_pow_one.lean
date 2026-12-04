-- Prove2me | Theorems.hex_56.hex_16.Thm_GlobalTheory_TwoFrames_exists_sec_of_pow_one
-- name    : GlobalTheory.TwoFrames.exists_sec_of_pow_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:47:37.348216+00:00
-- url     : https://prove2.me/theorems/5616cc9f-b497-5e38-bcf7-6ab11c58881c
-- title:
--   Two Frames: exists sec of pow one
-- statement:
--   The Two Frames construction uses the exists sec of pow one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TwoRigidifiedThetaFramesOnFibre.lean#L26-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TwoRigidifiedThetaFramesOnFibre.lean#L26-L47

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_47.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TwoRigidifiedThetaFramesOnFibre
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TwoFrames

theorem GlobalTheory.TwoFrames.exists_sec_of_pow_one {Z Z' : Scheme.{0}} {L : LB Z} {p : Z' ⟶ Z} (σ : SecP L p 1) :
    ∃ s : (L.pull p).Sec, ∀ (j : L.ι) (x : Sp ℂ ⟶ Z'), ⊤ ≤ (x ≫ p) ⁻¹ᵁ L.U j →
      valAt' x ((L.pull p).U (fun _ => j)) (s.f (fun _ => j)) = ArcPts.sval σ x j := by sorry
