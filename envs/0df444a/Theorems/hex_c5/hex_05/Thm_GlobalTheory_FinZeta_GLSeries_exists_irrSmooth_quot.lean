-- Prove2me | Theorems.hex_c5.hex_05.Thm_GlobalTheory_FinZeta_GLSeries_exists_irrSmooth_quot
-- name    : GlobalTheory.FinZeta.GLSeries.exists_irrSmooth_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:09:42.968317+00:00
-- url     : https://prove2.me/theorems/c5055cd1-cf24-5c90-9547-1a2fc6869494
-- title:
--   GLSeries: exists irr Smooth quot
-- statement:
--   The GLSeries construction uses the exists irr Smooth quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumHeckeEigenvalueGeneratingSeriesGL.lean#L98-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumHeckeEigenvalueGeneratingSeriesGL.lean#L98-L130

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvalues
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumHeckeEigenvalueGeneratingSeriesGL
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsDedekindDomain NumberField Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LocGL GlobalTheory.LGrp GlobalTheory.SplitWeil
open scoped Pointwise
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.GLSeries
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.FinZeta.GLSeries.exists_irrSmooth_quot (ρ : Representation ℂ G V) {K : Subgroup G} (hK : IsOpen (K : Set G)) {x : V} (hx : x ≠ 0)
    (hxK : x ∈ fixed ρ K) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (π : Representation ℂ G W) (f : cyc ρ x →ₗ[ℂ] W),
      IsIrrSmooth π ∧ (∀ g y, f (sub ρ (cyc ρ x) (cyc_stable ρ x) g y) = π g (f y)) ∧
        f ⟨x, self_mem_cyc ρ x⟩ ≠ 0 := by sorry
