-- Prove2me | Theorems.hex_d7.hex_13.Thm_GlobalTheory_FinZeta_GLSeries_exists_coMax
-- name    : GlobalTheory.FinZeta.GLSeries.exists_coMax
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:18.476821+00:00
-- url     : https://prove2.me/theorems/d71359f6-5ea7-5234-bdd7-2239ca886f1c
-- title:
--   GLSeries: exists co Max
-- statement:
--   The GLSeries construction uses the exists co Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumHeckeEigenvalueGeneratingSeriesGL.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumHeckeEigenvalueGeneratingSeriesGL.lean#L47-L64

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

theorem GlobalTheory.FinZeta.GLSeries.exists_coMax (σ : Representation ℂ G V) {y : V} (hy : y ≠ 0) :
    ∃ M : Submodule ℂ V, (∀ g, ∀ v ∈ M, σ g v ∈ M) ∧ y ∉ M ∧
      ∀ M' : Submodule ℂ V, M ≤ M' → (∀ g, ∀ v ∈ M', σ g v ∈ M') → y ∉ M' → M' = M := by sorry
