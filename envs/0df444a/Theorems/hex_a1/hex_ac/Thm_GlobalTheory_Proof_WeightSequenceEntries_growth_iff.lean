-- Prove2me | Theorems.hex_a1.hex_ac.Thm_GlobalTheory_Proof_WeightSequenceEntries_growth_iff
-- name    : GlobalTheory.Proof.WeightSequenceEntries.growth_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:53:03.160687+00:00
-- url     : https://prove2.me/theorems/a1acdc97-27f6-546e-8bc7-8a7dccf95bec
-- title:
--   Weight Sequence Entries: growth iff
-- statement:
--   The Weight Sequence Entries construction uses the growth iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSequenceGuards.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSequenceGuards.lean#L62-L65

import Mathlib
import Definitions.hex_73.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedWittNormSquare
import Definitions.hex_44.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedLastEntry
import Definitions.hex_ef.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSequenceGuards
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.WeightSequenceEntries
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.Proof.WeightSequenceEntries.growth_iff {ι : Type} [Fintype ι] {a b : ℕ} (G : VCx ι a b → ℂ) (S : ℝ) (r : ι → ℝ) :
    (∀ z, ‖G z‖ ≤ S * Real.exp (PaddedWittNormSquare.unitNormSq r z / 2)) ↔
      ∀ z, ‖G z‖ ≤ S * Real.exp (PaddedLastEntry.unitSq r z / 2) := by sorry
