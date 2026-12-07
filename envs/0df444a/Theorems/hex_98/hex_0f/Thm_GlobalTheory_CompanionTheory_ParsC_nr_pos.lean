-- Prove2me | Theorems.hex_98.hex_0f.Thm_GlobalTheory_CompanionTheory_ParsC_nr_pos
-- name    : GlobalTheory.CompanionTheory.ParsC.nr_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:22:54.074518+00:00
-- url     : https://prove2.me/theorems/980f1fc2-4c2c-5e75-a6a4-ac0e71b016ef
-- title:
--   Pars C: nr pos
-- statement:
--   The Pars C construction uses the nr pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L123-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L123-L133

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC

theorem GlobalTheory.CompanionTheory.ParsC.nr_pos (κ : M22) (h : (Matrix.of κ).det ≠ 0) : 0 < nr κ := by sorry
