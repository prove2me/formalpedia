-- Prove2me | Theorems.hex_4d.hex_d6.Thm_GlobalTheory_Ex_GtValues_exists_gt_pt
-- name    : GlobalTheory.Ex.GtValues.exists_gt_pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:05:36.804231+00:00
-- url     : https://prove2.me/theorems/4dd64f95-946d-58bc-b91a-cf2e91f487d9
-- title:
--   Gt Values: exists gt pt
-- statement:
--   The Gt Values construction uses the exists gt pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusTorsionPointsCorrespondValues.lean#L59-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusTorsionPointsCorrespondValues.lean#L59-L75

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.GtValues
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
include hJ

theorem GlobalTheory.Ex.GtValues.exists_gt_pt (b : TF (R := R) F ⟶ D.P.A) (v : D.X → ((TF (R := R) F).left.presheaf.stalk y)ˣ) (m₀ : v 0 = 1)
    (m : ∀ χ χ', v (χ + χ') * th D y J (cP D _ χ) (cP D _ χ') b = v χ * v χ') :
    ∃ g : GtPtF D F, g.b = b ∧ ∀ χ, val (g.s χ) (𝟙 _) y J = v χ := by sorry
