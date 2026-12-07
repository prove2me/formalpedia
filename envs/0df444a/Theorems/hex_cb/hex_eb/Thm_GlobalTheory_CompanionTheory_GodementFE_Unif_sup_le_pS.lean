-- Prove2me | Theorems.hex_cb.hex_eb.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_sup_le_pS
-- name    : GlobalTheory.CompanionTheory.GodementFE.Unif.sup_le_pS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:41.365304+00:00
-- url     : https://prove2.me/theorems/cbeba173-d53d-5a71-b34d-0b1ce2404eb1
-- title:
--   Unif: sup le p S
-- statement:
--   The Unif construction uses the sup le p S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierBoundSeminorm.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierBoundSeminorm.lean#L40-L43

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Unif

theorem GlobalTheory.CompanionTheory.GodementFE.Unif.sup_le_pS (s : Finset (ℕ × ℕ)) {N : ℕ} (h : ∀ i ∈ s, i.1 ≤ N ∧ i.2 ≤ N) (f : Sp) :
    (s.sup (schwartzSeminormFamily ℝ (Fin 2 → ℂ) ℂ)) f ≤ pS N f := by sorry
