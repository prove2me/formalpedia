-- Prove2me | Theorems.hex_53.hex_13.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_hh_comm
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.hh_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:16:55.444369+00:00
-- url     : https://prove2.me/theorems/53130a8f-bf73-5c89-aa31-f2542d1b43a4
-- title:
--   HCD: hh comm
-- statement:
--   The HCD construction uses the hh comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L162-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L162-L177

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
variable {V : Type} [AddCommGroup V] [Module ℂ V] {lev : Fin n → ℕ}
  {E1 E2 : Fin n → Fin n → Module.End ℂ V}

theorem GlobalTheory.CompanionTheory.PairMult.HCD.hh_comm (lev : Fin n → ℕ) {E : Fin n → Fin n → Module.End ℂ V} (hE : GlRel E) (a b : Fin n) :
    hh lev E * E a b - E a b * hh lev E = (((lev a : ℕ) : ℂ) - ((lev b : ℕ) : ℂ)) • E a b := by sorry
