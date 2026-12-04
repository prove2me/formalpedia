-- Prove2me | Theorems.hex_54.hex_f3.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_mem_NV
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.mem_NV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:17:21.757115+00:00
-- url     : https://prove2.me/theorems/54f373a3-3709-5675-ae11-c10353412abf
-- title:
--   HCD: mem NV
-- statement:
--   The HCD construction uses the mem NV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L108-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L108-L130

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompanionTheory.PairMult.HCD.mem_NV (hm : Monotone lev) (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    {x : Bool × Fin n × Fin n} (h : lev x.2.1 < lev x.2.2) (w : V) :
    op E1 E2 x w ∈ NV lev E1 E2 := by sorry
