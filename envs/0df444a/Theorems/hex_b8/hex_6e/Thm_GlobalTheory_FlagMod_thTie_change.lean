-- Prove2me | Theorems.hex_b8.hex_6e.Thm_GlobalTheory_FlagMod_thTie_change
-- name    : GlobalTheory.FlagMod.thTie_change
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:09:21.980092+00:00
-- url     : https://prove2.me/theorems/b86ea9c0-c309-5c97-9a0b-99f695c3aff9
-- title:
--   Flag Mod: th Tie change
-- statement:
--   The Flag Mod construction uses the th Tie change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsAlgHomOfComp.lean#L349-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsAlgHomOfComp.lean#L349-L360

import Mathlib
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_c0.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IndepPts
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCombAtIffCoordinateCombination
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_59.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrPtTie
import Definitions.hex_50.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TieBaseChange
import Definitions.hex_ba.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AppLEInjective
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {S T : Type} [CommRing S] [CommRing T]
variable [Algebra c.F S]

theorem GlobalTheory.FlagMod.thTie_change (M M' : GChart Y) {x : Sp S ⟶ Y.X} (h : ⊤ ≤ x ⁻¹ᵁ M.U) (h' : ⊤ ≤ x ⁻¹ᵁ M'.U)
    (hh : ⊤ ≤ x ⁻¹ᵁ (M.U ⊓ M'.U)) {x₀ : Sp S ⟶ Xo.X} (Λ : M.toMChart.Lift (ev x M.U h) x₀)
    (Λ' : M'.toMChart.Lift (ev x M'.U h') x₀) {s s' : LB.Sec (PPx x₀)} (hs : Λ.ThTie s) (hs' : Λ'.ThTie s')
    (i : (PPx x₀).ι) : s'.f i = scal x₀ (ev x _ hh (thRat M M')) i * s.f i := by sorry
