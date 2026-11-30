-- Prove2me | Theorems.hex_9b.hex_4e.Thm_GlobalTheory_ParHecke_Model_isGen_rank_one
-- name    : GlobalTheory.ParHecke.Model.isGen_rank_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:17.778837+00:00
-- url     : https://prove2.me/theorems/9b4e30f1-bb91-4666-81d5-b023e6f5e676
-- title:
--   Model: is Gen rank one
-- statement:
--   The Model construction uses the is Gen rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsCompactParahoric.lean#L59-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsCompactParahoric.lean#L59-L82

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCompactParahoric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

theorem GlobalTheory.ParHecke.Model.isGen_rank_one (χ : kˣ →* ℂˣ) (ϖ : kˣ) (b : ℂˣ) :
    IsGen (detRep (Empty ⊕ Unit) χ) χ ϖ {b} (1 : ℂ) ↔ b = χ ϖ := by sorry
