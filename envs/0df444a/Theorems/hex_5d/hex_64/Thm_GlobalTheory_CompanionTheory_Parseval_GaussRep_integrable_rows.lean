-- Prove2me | Theorems.hex_5d.hex_64.Thm_GlobalTheory_CompanionTheory_Parseval_GaussRep_integrable_rows
-- name    : GlobalTheory.CompanionTheory.Parseval.GaussRep.integrable_rows
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:49.370435+00:00
-- url     : https://prove2.me/theorems/5d64de35-b348-5cca-9eac-13c0df664036
-- title:
--   Gauss Rep: integrable rows
-- statement:
--   The Gauss Rep construction uses the integrable rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeEqIntegralGau.lean#L26-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeEqIntegralGau.lean#L26-L70

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.GaussRep

theorem GlobalTheory.CompanionTheory.Parseval.GaussRep.integrable_rows (Φ : Sw) (h : M22) (hd : (Matrix.of h).det ≠ 0) :
    Integrable (fun z : Fin 2 → ℝ => Φ (Matrix.of.symm (Matrix.of h * blk z))) := by sorry
