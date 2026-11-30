-- Prove2me | Theorems.hex_d1.hex_7c.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_d01
-- name    : GlobalTheory.SuperconnSmooth.contDiffOn_d01
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:57:35.621746+00:00
-- url     : https://prove2.me/theorems/d17c6bec-8e82-4f79-8cea-db1292ba1f0e
-- title:
--   Superconn Smooth: cont Diff On d01
-- statement:
--   The Superconn Smooth construction uses the cont Diff On d01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L26-L32

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [SMulCommClass ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [SMulCommClass ℝ ℂ W]
  {f : V → W} {U : Set V} {p v : X → V} {s : Set X}

theorem GlobalTheory.SuperconnSmooth.contDiffOn_d01 (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hp : ContDiffOn ℝ ∞ p s)
    (hm : MapsTo p s U) (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun x => d01 f (p x) (v x)) s := by sorry
