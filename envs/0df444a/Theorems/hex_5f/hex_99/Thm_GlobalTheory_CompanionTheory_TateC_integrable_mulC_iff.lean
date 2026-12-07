-- Prove2me | Theorems.hex_5f.hex_99.Thm_GlobalTheory_CompanionTheory_TateC_integrable_mulC_iff
-- name    : GlobalTheory.CompanionTheory.TateC.integrable_mulC_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:05.068679+00:00
-- url     : https://prove2.me/theorems/5f99574b-5b55-5491-ab75-8a4e9aac580a
-- title:
--   Tate C: integrable mul C iff
-- statement:
--   The Tate C construction uses the integrable mul C iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateLocalL1.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateLocalL1.lean#L52-L63

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3.K Ad3.K.LC Ad3.K.LC.C
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateC

theorem GlobalTheory.CompanionTheory.TateC.integrable_mulC_iff (g : ℂ → ℂ) :
    Integrable (fun a : ℂˣ => g a) mulC ↔ Integrable (fun x : ℂ => (‖x‖ ^ 2)⁻¹ • g x) volume := by sorry
