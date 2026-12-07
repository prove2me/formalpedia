-- Prove2me | Theorems.hex_68.hex_66.Thm_GlobalTheory_CompanionTheory_UnifAlpha_exists_monic_aeval_add_of_kill
-- name    : GlobalTheory.CompanionTheory.UnifAlpha.exists_monic_aeval_add_of_kill
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:07:30.101214+00:00
-- url     : https://prove2.me/theorems/6866823d-5e00-59c9-9bca-be055b667db5
-- title:
--   Unif Alpha: exists monic aeval add of kill
-- statement:
--   The Unif Alpha construction uses the exists monic aeval add of kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMonicAevalAddOfKill.lean#L29-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMonicAevalAddOfKill.lean#L29-L105

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
import Definitions.hex_c5.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchLieDerivativeExists
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSpanFiniteDimStable
import Definitions.hex_dc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOperatorEqCasimirSum
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirMemCenterEnveloping
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMonicAevalMemOfLeSup
import Definitions.hex_d9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AveragePreservesKFiniteness
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
import Definitions.hex_9a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMonicAevalAddOfKill
import Theorems.hex_01.hex_84.Thm_GlobalTheory_Chain_IoLift_FockOrbit_CoefCont_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction MeasureTheory PositivityTheory.Affgl
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnifAlpha
open AutomorphicForm GlobalTheory.CompanionTheory.ArchSmooth GlobalTheory.CompanionTheory.HCRep

theorem GlobalTheory.CompanionTheory.UnifAlpha.exists_monic_aeval_add_of_kill {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A B : Module.End ℂ M) (hc : Commute A B) (q r : Polynomial ℂ) (hq : q.Monic) (hr : r.Monic) :
    ∃ P : Polynomial ℂ, P.Monic ∧ 0 < P.natDegree ∧ ∀ m, Polynomial.aeval A q m = 0 →
      Polynomial.aeval B r m = 0 → Polynomial.aeval (A + B) P m = 0 := by sorry
