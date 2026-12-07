-- Prove2me | Theorems.hex_54.hex_48.Thm_GlobalTheory_CompanionTheory_PerUInt_inv_pow_le_phi_prod
-- name    : GlobalTheory.CompanionTheory.PerUInt.inv_pow_le_phi_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:29.500086+00:00
-- url     : https://prove2.me/theorems/54486085-42ab-5b85-b050-70cccac37cd5
-- title:
--   Per UInt: inv pow le phi prod
-- statement:
--   The Per UInt construction uses the inv pow le phi prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodIntegrandMajorant.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodIntegrandMajorant.lean#L15-L41

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_0e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegralBoundOfParts
import Definitions.hex_44.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodIntegrandMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt

theorem GlobalTheory.CompanionTheory.PerUInt.inv_pow_le_phi_prod (h : Ad3.LR.M22) (N : ℕ) (hN : 8 ≤ N) :
    1 / (1 + ‖h‖) ^ N ≤ phi (h 0 0) * phi (h 1 0) * (phi (h 0 1) * phi (h 1 1)) := by sorry
