-- Prove2me | Theorems.hex_a9.hex_26.Thm_GlobalTheory_MumCmp_TranslC_rearr
-- name    : GlobalTheory.MumCmp.TranslC.rearr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:48:24.833716+00:00
-- url     : https://prove2.me/theorems/a9267285-d1a3-59ee-a2f0-8916c6d35f32
-- title:
--   Transl C: rearr
-- statement:
--   The Transl C construction uses the rearr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationsTranslationPeriodMapsCorrespond.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationsTranslationPeriodMapsCorrespond.lean#L68-L71

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLocalRingQuotientPow
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_7f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTransportLinCombIsoStatement
import Definitions.hex_d1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalSumTwistCubeIdentityStatement
import Definitions.hex_7e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationsTranslationPeriodMapsCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumCmp GlobalTheory.MumCmp.TranslC
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D₂ : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.MumCmp.TranslC.rearr {U : Type} [CommGroup U] (W a θ c : U) : W * a * θ * c⁻¹ = W * θ * (a * c⁻¹) := by sorry
