-- Prove2me | Theorems.hex_8d.hex_3e.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_mem_JJ_of
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.mem_JJ_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:17:00.060535+00:00
-- url     : https://prove2.me/theorems/8d3e2f48-26f4-5604-bfa3-bd08560ce926
-- title:
--   HCD: mem JJ of
-- statement:
--   The HCD construction uses the mem JJ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L54-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L54-L76

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.PairMult.HCD.mem_JJ_of {Z : Module.End ℂ V} {N : Submodule ℂ V} (hZ : ∀ y ∈ N, Z y ∈ N)
    {t p : Module.End ℂ V} (ht : adZ Z t = 0) (hp : p ∈ PP Z) (h : t - p ∈ JJ N) : t ∈ JJ N := by sorry
