-- Prove2me | Theorems.hex_d4.hex_7d.Thm_GlobalTheory_CompanionTheory_RgHe_Frame_pfZero
-- name    : GlobalTheory.CompanionTheory.RgHe.Frame.pfZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:32:23.082679+00:00
-- url     : https://prove2.me/theorems/d47dfcfd-8935-59bf-8671-b540a7f9d6d3
-- title:
--   Frame: pf Zero
-- statement:
--   The Frame construction uses the pf Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionDiagonalIdentity.lean#L89-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionDiagonalIdentity.lean#L89-L107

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

theorem GlobalTheory.CompanionTheory.RgHe.Frame.pfZero {m : ℕ} (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ)
    (hinj : Function.Injective (Sum.elim d d')) (i : Fin (m + 1)) :
    d i - pfX d d' + ∑ j, pfR d d' j / (d i - d' j) = 0 := by sorry
