-- Prove2me | Theorems.hex_d6.hex_af.Thm_GlobalTheory_Cusp_Shear_Rg_exists_measurable_addSection
-- name    : GlobalTheory.Cusp.Shear.Rg.exists_measurable_addSection
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:02:58.99813+00:00
-- url     : https://prove2.me/theorems/d6af6b42-2ea3-5bcc-a6bd-aa497ac6ac42
-- title:
--   Rg: exists measurable add Section
-- statement:
--   The Rg construction uses the exists measurable add Section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/IntegralSectionEqConstTermOn.lean#L14-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/IntegralSectionEqConstTermOn.lean#L14-L65

import Mathlib
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_17.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdHomeoSymmApplySnd
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactNormalSubgroupFibration
import Definitions.hex_56.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactFibrationSectionMeasure
import Definitions.hex_0f.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_IntegralSectionEqConstTermOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Shear GlobalTheory.Cusp.Shear.Rg

theorem GlobalTheory.Cusp.Shear.Rg.exists_measurable_addSection : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ N : Subgroup G) [DiscreteTopology Γ]
    (V : Type) [AddCommGroup V] [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    (Λ : AddSubgroup V) (s : V → G) (π : N → V), Continuous s → (∀ v w, s (v + w) = s v * s w) → (∀ v, s v ∈ N) →
    (∀ (a : N) (v : V), (a : G) = s v → π a = v) → (∀ v ∈ Λ, s v ∈ Γ) →
    ∃ B : Set V, MeasurableSet B ∧ ∀ v : V, ∃! w : Λ, (w : V) + v ∈ B := by sorry
