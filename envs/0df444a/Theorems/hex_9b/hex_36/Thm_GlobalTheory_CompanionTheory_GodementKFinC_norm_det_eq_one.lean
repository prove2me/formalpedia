-- Prove2me | Theorems.hex_9b.hex_36.Thm_GlobalTheory_CompanionTheory_GodementKFinC_norm_det_eq_one
-- name    : GlobalTheory.CompanionTheory.GodementKFinC.norm_det_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:05.299422+00:00
-- url     : https://prove2.me/theorems/9b36ef74-d4ea-5853-b7c8-3ad5c2eef3a6
-- title:
--   Godement KFin C: norm det eq one
-- statement:
--   The Godement KFin C construction uses the norm det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeKFixed.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeKFixed.lean#L40-L46

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzStable
import Definitions.hex_d8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeKFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.K Ad3.K.LC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementKFinC
open GlobalTheory.CompanionTheory.GodementSectionC

theorem GlobalTheory.CompanionTheory.GodementKFinC.norm_det_eq_one (o : Matrix (Fin 3) (Fin 3) ℂ) (ho : o * oᴴ = 1) : ‖o.det‖ = 1 := by sorry
