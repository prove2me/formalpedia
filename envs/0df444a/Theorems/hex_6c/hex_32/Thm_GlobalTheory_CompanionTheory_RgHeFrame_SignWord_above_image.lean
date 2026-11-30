-- Prove2me | Theorems.hex_6c.hex_32.Thm_GlobalTheory_CompanionTheory_RgHeFrame_SignWord_above_image
-- name    : GlobalTheory.CompanionTheory.RgHeFrame.SignWord.above_image
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:27.309137+00:00
-- url     : https://prove2.me/theorems/6c32ee2c-8902-5193-8bde-62edf05de0b0
-- title:
--   Sign Word: above image
-- statement:
--   The Sign Word construction uses the above image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterlacingSignatureParity.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterlacingSignatureParity.lean#L77-L87

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterlacingSignatureParity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeFrame GlobalTheory.CompanionTheory.RgHeFrame.SignWord
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgHeFrame.SignWord.above_image (d : Fin (n + 1) → ℝ) (d' : Fin n → ℝ)
    (hv : Function.Injective (Sum.elim d d')) :
    (univ : Finset (Fin (n + 1) ⊕ Fin n)).image (fun x => above d d' (Sum.elim d d' x)) =
      range (2 * n + 1) := by sorry
