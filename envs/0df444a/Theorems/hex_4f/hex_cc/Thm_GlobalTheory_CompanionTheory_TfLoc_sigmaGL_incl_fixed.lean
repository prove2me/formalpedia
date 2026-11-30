-- Prove2me | Theorems.hex_4f.hex_cc.Thm_GlobalTheory_CompanionTheory_TfLoc_sigmaGL_incl_fixed
-- name    : GlobalTheory.CompanionTheory.TfLoc.sigmaGL_incl_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:20.405946+00:00
-- url     : https://prove2.me/theorems/4fccdd6f-6613-43e0-9274-2beb7284346a
-- title:
--   Tf Loc: sigma GL incl fixed
-- statement:
--   The Tf Loc construction uses the sigma GL incl fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCommutesSeparableHolds.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCommutesSeparableHolds.lean#L8-L15

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_da.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCommutesSeparableHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc

theorem GlobalTheory.CompanionTheory.TfLoc.sigmaGL_incl_fixed {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (σ : E ≃ₐ[k] E) (γ : GL (Fin n) k) :
    sigmaGL σ (incl γ : GL (Fin n) E) = incl γ := by sorry
