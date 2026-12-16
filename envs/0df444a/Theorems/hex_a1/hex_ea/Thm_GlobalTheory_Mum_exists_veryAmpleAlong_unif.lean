-- Prove2me | Theorems.hex_a1.hex_ea.Thm_GlobalTheory_Mum_exists_veryAmpleAlong_unif
-- name    : GlobalTheory.Mum.exists_veryAmpleAlong_unif
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:19:31.609479+00:00
-- url     : https://prove2.me/theorems/a1ea04d0-2c15-5e95-9faf-3d0116a9f546
-- title:
--   Mum: exists very Ample Along unif
-- statement:
--   The Mum construction uses the exists very Ample Along unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVeryAmpleFourthPowerUniformisedGroup.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVeryAmpleFourthPowerUniformisedGroup.lean#L15-L20

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfIsDominant
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_ff.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVeryAmpleFourthPowerPolarisedAbelianFieldStatement
import Definitions.hex_fb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VeryAmpleAlongPullbackTransportIsoStatement
import Definitions.hex_bd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSectionsUniformisedGroupPowerStatement
import Definitions.hex_76.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVeryAmpleFourthPowerUniformisedGroup
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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

theorem GlobalTheory.Mum.exists_veryAmpleAlong_unif : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (U : Unif I D A G), ∃ (m : ℕ) (σ : Fin (m + 1) → H0 U.LG.L 4), VeryAmpleAlong ((Over.pullback (jK R)).obj G).hom (pullback.fst G.hom (jK R)) U.LG.L σ := by sorry
