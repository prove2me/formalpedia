-- Prove2me | Theorems.hex_aa.hex_2f.Thm_GlobalTheory_CompanionTheory_TateC_integrable_chC
-- name    : GlobalTheory.CompanionTheory.TateC.integrable_chC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:03.05357+00:00
-- url     : https://prove2.me/theorems/aa2f5357-97bf-56d3-bbd9-b0e18beb68df
-- title:
--   Tate C: integrable ch C
-- statement:
--   The Tate C construction uses the integrable ch C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateLocalL1.lean#L159-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateLocalL1.lean#L159-L178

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

theorem GlobalTheory.CompanionTheory.TateC.integrable_chC (F : ℂ → ℂ) (n : ℤ) (s : ℂ) (hm : AEStronglyMeasurable F volume)
    (h : Integrable (fun x : ℂ => F x * ((‖x‖ ^ (2 * (s.re - 1)) : ℝ) : ℂ))) :
    Integrable (fun a : ℂˣ => F a * chC n s a) mulC := by sorry
