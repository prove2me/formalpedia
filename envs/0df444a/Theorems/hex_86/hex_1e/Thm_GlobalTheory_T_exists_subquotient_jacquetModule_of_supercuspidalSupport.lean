-- Prove2me | Theorems.hex_86.hex_1e.Thm_GlobalTheory_T_exists_subquotient_jacquetModule_of_supercuspidalSupport
-- name    : GlobalTheory.T.exists_subquotient_jacquetModule_of_supercuspidalSupport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:16:38.934282+00:00
-- url     : https://prove2.me/theorems/861ef440-5ffc-5e4e-93d2-c03bf6af946e
-- title:
--   T: exists subquotient jacquet Module of supercuspidal Support
-- statement:
--   The T construction uses the exists subquotient jacquet Module of supercuspidal Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubquotientJacquetModuleOfSupercuspidalSupStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubquotientJacquetModuleOfSupercuspidalSupStatement.lean#L11-L12

import Mathlib
import Definitions.hex_eb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubquotientJacquetModuleOfSupercuspidalSup
import Mathlib
import Definitions.hex_37.hex_14.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInduction_aa5ea5fdca2dd31e
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_65.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubquotientJacquetModuleOfSupercuspidalSupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_subquotient_jacquetModule_of_supercuspidalSupport : GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.ZelevinskyPolynomialRing → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (x : IrrGL k) (s : Multiset (IrrGL k)), HasSupport x.rep s → ∃ (r : ℕ) (u : Fin r → IrrGL k) (e : (Σ a, Fin (u a).1) ≃ Fin x.1), (∀ a, u a ∈ s) ∧ IsSubquotient (piTensor fun a => (u a).rep) (jac e x.rep) := by sorry
