-- Prove2me | Theorems.hex_9e.hex_78.Thm_GlobalTheory_CompanionTheory_SobCube_Tl_cons
-- name    : GlobalTheory.CompanionTheory.SobCube.Tl_cons
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:19:31.524218+00:00
-- url     : https://prove2.me/theorems/9e7862ec-ee18-5d53-95ec-c16be6623c98
-- title:
--   Sob Cube: Tl cons
-- statement:
--   The Sob Cube construction uses the Tl cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L102-L103

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_e2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ENNReal
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobCube

theorem GlobalTheory.CompanionTheory.SobCube.Tl_cons {ι : Type} [DecidableEq ι] (i : ι) (l : List ι) :
    Tl (i :: l) = Tl l ∪ (Tl l).image (fun M => M ++ [i]) := by sorry
