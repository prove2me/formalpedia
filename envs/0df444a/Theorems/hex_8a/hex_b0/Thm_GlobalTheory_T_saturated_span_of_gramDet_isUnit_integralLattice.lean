-- Prove2me | Theorems.hex_8a.hex_b0.Thm_GlobalTheory_T_saturated_span_of_gramDet_isUnit_integralLattice
-- name    : GlobalTheory.T.saturated_span_of_gramDet_isUnit_integralLattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:35:06.51513+00:00
-- url     : https://prove2.me/theorems/8ab0b8d0-fc28-58bb-a302-8e4426811242
-- title:
--   T: saturated span of gram Det is Unit integral Lattice
-- statement:
--   The T construction uses the saturated span of gram Det is Unit integral Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SaturatedSpanOfGramDetIsUnitIntegralLatticeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SaturatedSpanOfGramDetIsUnitIntegralLatticeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_6e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SaturatedSpanOfGramDetIsUnitIntegralLattice
import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_44.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SaturatedSpanOfGramDetIsUnitIntegralLatticeStatement
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.saturated_span_of_gramDet_isUnit_integralLattice : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {ι : Type} [Fintype ι] [DecidableEq ι] (Λ : Submodule M.L.O V) (hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, H.h x y ∈ M.L.O) (m : ι → V) (hm : ∀ i, m i ∈ Λ) (hdet : IsUnitO M (H.gram m).det), ∀ v ∈ Λ, v ∈ Submodule.span E (Set.range m) → v ∈ Submodule.span M.L.O (Set.range m) := by sorry
