-- Prove2me | Theorems.hex_d5.hex_b2.Thm_GlobalTheory_CompanionTheory_PerUInt_Outer_rpow_anti
-- name    : GlobalTheory.CompanionTheory.PerUInt.Outer.rpow_anti
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:44.207839+00:00
-- url     : https://prove2.me/theorems/d5b2c5cd-b7a8-59f7-b018-eae85a8dc4e3
-- title:
--   Outer: rpow anti
-- statement:
--   The Outer construction uses the rpow anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableRadialCutoffWeight.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableRadialCutoffWeight.lean#L53-L54

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_77.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableRadialCutoffWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt GlobalTheory.CompanionTheory.PerUInt.Outer

theorem GlobalTheory.CompanionTheory.PerUInt.Outer.rpow_anti {x y r : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hr : r ≤ 0) : y ^ r ≤ x ^ r := by sorry
