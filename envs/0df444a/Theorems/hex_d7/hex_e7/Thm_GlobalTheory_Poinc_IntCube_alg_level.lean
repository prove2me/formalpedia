-- Prove2me | Theorems.hex_d7.hex_e7.Thm_GlobalTheory_Poinc_IntCube_alg_level
-- name    : GlobalTheory.Poinc.IntCube.alg_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:46:02.720316+00:00
-- url     : https://prove2.me/theorems/d7e7322f-d62e-56c0-8bd5-35724473c978
-- title:
--   Int Cube: alg level
-- statement:
--   The Int Cube construction uses the alg level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFramesRespectCubicalStructures.lean#L164-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFramesRespectCubicalStructures.lean#L164-L176

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFConstMul
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HRedFst
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGeneratorRigidificationAllLevels
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CubBoxVal
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_75.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfLevels
import Definitions.hex_23.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFramesRespectCubicalStructures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory.Poinc.Tors
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.IntCube
open GlobalTheory.Poinc.IntEval GlobalTheory.WCub
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {G : Over (Sp R)} {D : DegData R I}
  {A : PolAV (Sp (FractionRing R))} [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.Poinc.IntCube.alg_level {U : Type} [CommGroup U] (f t w : Finset (Fin 3) → U) (ρ u u' cG cD : U)
    (h : ∀ S, t S * w S * f S = ρ)
    (hf : f {0, 1, 2} * f {0} * f {1} * f {2} = u * (cG * (f {0, 1} * f {0, 2} * f {1, 2} * f ∅)))
    (ht : (t {0, 1, 2})⁻¹ * (t {0})⁻¹ * (t {1})⁻¹ * (t {2})⁻¹ =
      u' * (cD * ((t {0, 1})⁻¹ * (t {0, 2})⁻¹ * (t {1, 2})⁻¹ * (t ∅)⁻¹)))
    (hc : cD = w {0, 1, 2} * w {0} * w {1} * w {2} * (w {0, 1} * w {0, 2} * w {1, 2} * w ∅)⁻¹ * cG) : u = u' := by sorry
