-- Prove2me | Theorems.hex_59.hex_89.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_tauC
-- name    : GlobalTheory.SuperconnSmooth.contDiffOn_tauC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:57:15.976344+00:00
-- url     : https://prove2.me/theorems/59894695-af97-4d8e-8c6d-d92346abba65
-- title:
--   Superconn Smooth: cont Diff On tau C
-- statement:
--   The Superconn Smooth construction uses the cont Diff On tau C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L55-L57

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.SuperconnSmooth.contDiffOn_tauC (hτ : IsPeriodMap B τ) (i j : Fin g) :
    ContDiffOn ℂ ∞ (fun b => τ b i j) B := by sorry
