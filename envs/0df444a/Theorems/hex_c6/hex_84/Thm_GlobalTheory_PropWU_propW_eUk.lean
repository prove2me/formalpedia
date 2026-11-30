-- Prove2me | Theorems.hex_c6.hex_84.Thm_GlobalTheory_PropWU_propW_eUk
-- name    : GlobalTheory.PropWU.propW_eUk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:24:52.128973+00:00
-- url     : https://prove2.me/theorems/c684b900-700e-5356-a2a0-b33e6157728c
-- title:
--   Prop WU: prop W e Uk
-- statement:
--   The Prop WU construction uses the prop W e Uk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIdempotentLocalShareBadTuplesLe.lean#L180-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIdempotentLocalShareBadTuplesLe.lean#L180-L316

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneSubTwoDivLeSquarefreeLabelMass
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassRootsNotDistinctLe
import Definitions.hex_53.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MassNotRootsAvoidLe
import Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassHasDivisorOfDegreeLe
import Definitions.hex_f6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassNoLargePrimeFactorLe
import Definitions.hex_30.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodSquarefreeLabelTuplesWeightGe
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvFiveLogLeSumInvPrimesStatement
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIdempotentLocalShareBadTuplesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical
open GlobalTheory.BadShare
open GlobalTheory GlobalTheory.PropWU

theorem GlobalTheory.PropWU.propW_eUk : ∀ (D : Formalism.BasicNotions.D7) (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ), (∀ k, ψ₀ k ≠ 1) →
    Formalism.MainNotions.ArithmeticCylinders.admLq D → Formalism.MainNotions.ArithmeticCylinders.TieAdmG D → 100 ≤ D.R.r → (∀ k : Fin 2, 2 ^ 12 ≤ D.host.g k) →
    ∀ (k : Fin 2) (S : Finset (Formalism.MainNotions.ArithmeticCylinders.Tup D k)), (∀ t ∈ S, ¬ Formalism.MainNotions.ArithmeticCylinders.goodAt D k t) →
    Formalism.MainNotions.ArithmeticCylinders.locShare D (fun k _ => Formalism.MainNotions.ArithmeticCylinders.eUk D k (ψ₀ k)) k S ≤
      3 * (D.R.f : ℝ) / (D.host.g k : ℝ) + 23 * (D.R.f : ℝ) * Real.log (D.host.g k : ℝ) / Real.sqrt (D.host.g k : ℝ) +
      2 * (D.R.f : ℝ) * (D.R.m : ℝ) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) +
        (1 + Real.log (D.R.r : ℝ)) / ((D.host.g k : ℝ) - 1)) +
      (D.R.r : ℝ) / 2 * (7 / 8 : ℝ) ^ D.R.f + Real.exp (-(D.R.f : ℝ) / (5 * Real.log (D.R.r : ℝ))) := by sorry
