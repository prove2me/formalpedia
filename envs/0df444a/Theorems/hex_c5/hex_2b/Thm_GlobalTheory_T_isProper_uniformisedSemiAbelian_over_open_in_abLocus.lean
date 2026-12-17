-- Prove2me | Theorems.hex_c5.hex_2b.Thm_GlobalTheory_T_isProper_uniformisedSemiAbelian_over_open_in_abLocus
-- name    : GlobalTheory.T.isProper_uniformisedSemiAbelian_over_open_in_abLocus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:16:37.839768+00:00
-- url     : https://prove2.me/theorems/c52be89d-c638-556c-a566-40343d77794b
-- title:
--   T: is Proper uniformised Semi Abelian over open in ab Locus
-- statement:
--   The T construction uses the is Proper uniformised Semi Abelian over open in ab Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperUniformisedSemiAbelianOverOpenInAbLocusStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperUniformisedSemiAbelianOverOpenInAbLocusStatement.lean#L12-L13

import Mathlib
import Definitions.hex_1d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperUniformisedSemiAbelianOverOpenInAbLocus
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_80.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperUniformisedSemiAbelianOverOpenInAbLocusStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isProper_uniformisedSemiAbelian_over_open_in_abLocus : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → Unif (maximalIdeal R) D A G → ∀ W : (Sp R).Opens, (W : Set (Sp R)) ⊆ abLocus G → IsProper (G.hom ∣_ W) := by sorry
