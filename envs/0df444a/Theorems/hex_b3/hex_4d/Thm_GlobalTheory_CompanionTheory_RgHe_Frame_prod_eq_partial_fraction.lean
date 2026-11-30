-- Prove2me | Theorems.hex_b3.hex_4d.Thm_GlobalTheory_CompanionTheory_RgHe_Frame_prod_eq_partial_fraction
-- name    : GlobalTheory.CompanionTheory.RgHe.Frame.prod_eq_partial_fraction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:32:23.325828+00:00
-- url     : https://prove2.me/theorems/b34d282b-a555-5cc2-bae9-ddf46ca8045c
-- title:
--   Frame: prod eq partial fraction
-- statement:
--   The Frame construction uses the prod eq partial fraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionDiagonalIdentity.lean#L32-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionDiagonalIdentity.lean#L32-L87

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_f1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionDiagonalIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHe GlobalTheory.CompanionTheory.RgHe.Frame
open Polynomial

theorem GlobalTheory.CompanionTheory.RgHe.Frame.prod_eq_partial_fraction {m : ℕ} (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ)
    (hd' : Function.Injective d') :
    (∏ i, (X - C (d i))) = (X - C (pfX d d')) * (∏ j, (X - C (d' j))) +
      ∑ j, C (pfR d d' j) * ∏ k ∈ univ.erase j, (X - C (d' k)) := by sorry
