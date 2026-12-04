-- Prove2me | Theorems.hex_71.hex_cb.Thm_GlobalTheory_CompanionTheory_ModP_mem_qAlg
-- name    : GlobalTheory.CompanionTheory.ModP.mem_qAlg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:28:01.975769+00:00
-- url     : https://prove2.me/theorems/71cb8c47-5f07-5180-a9dd-d7e06a915859
-- title:
--   Mod P: mem q Alg
-- statement:
--   The Mod P construction uses the mem q Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QMatInjective.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QMatInjective.lean#L70-L71

import Mathlib
import Definitions.hex_7e.hex_0d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_OppositeCellIntegration
import Definitions.hex_c6.hex_3d.Def_GroundTheory_AutomorphicForms_DixmierMalliavinHaar
import Definitions.hex_85.hex_17.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinLie
import Definitions.hex_32.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QMatInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GroundTheory.Automorphic
open scoped InnerProductSpace Topology ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModP
variable {n a : ℕ}

theorem GlobalTheory.CompanionTheory.ModP.mem_qAlg {ε : Fin n → Bool} {W : Flag n a} {Y : Matrix (Fin n) (Fin n) ℂ} :
    Y ∈ qAlg ε W ↔ ∀ i, ∀ y ∈ W i, Y *ᵥ y ∈ W i ∧ jAdj ε Y *ᵥ y ∈ W i := by sorry
