-- Prove2me | Theorems.hex_b4.hex_6a.Thm_P2M_GlobalTheory_T_exists_finite_dvr_torusExtension_specialFibre__9117a863b08c
-- name    : P2M_GlobalTheory_T_exists_finite_dvr_torusExtension_specialFibre__9117a863b08c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:50.732537+00:00
-- url     : https://prove2.me/theorems/b46af6a7-99ba-4563-ad82-5851187f9f82
-- title:
--   P2 M Global Theory T exists finite dvr torus Extension special Fibre  9117a863b08c: P2 M Global Theory T exists finite dvr torus Extension special Fibre  9117a863b08c
-- statement:
--   The P2 M Global Theory T exists finite dvr torus Extension special Fibre  9117a863b08c construction uses the P2 M Global Theory T exists finite dvr torus Extension special Fibre  9117a863b08c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFiniteDvrTorusExtensionSpecialFibreStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFiniteDvrTorusExtensionSpecialFibreStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteDvrTorusExtensionSpecialFibre
import Definitions.hex_fd.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_GenericFiberGluing_SemistableCompleteSplit
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteDvrTorusExtensionSpecialFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_finite_dvr_torusExtension_specialFibre__9117a863b08c : ∀ (V' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V'] [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] (G : Over (Spec (CommRingCat.of V'))) [GrpObj G], IsSemiAbelian G → ∃ (V'' : Type) (_ : CommRing V'') (_ : IsDomain V'') (_ : IsDiscreteValuationRing V'') (_ : IsAdicComplete (IsLocalRing.maximalIdeal V'') V'') (_ : Algebra V' V''), Module.Finite V' V'' ∧ Function.Injective (algebraMap V' V'') ∧ IsLocalHom (algebraMap V' V'') ∧ IsSemiAbelian (baseChange V' V'' G) ∧ Nonempty (TorusExtension (specialFibre V'' (baseChange V' V'' G))) := by sorry

alias «GlobalTheory».«T».«exists_finite_dvr_torusExtension_specialFibre'» := P2M_GlobalTheory_T_exists_finite_dvr_torusExtension_specialFibre__9117a863b08c
