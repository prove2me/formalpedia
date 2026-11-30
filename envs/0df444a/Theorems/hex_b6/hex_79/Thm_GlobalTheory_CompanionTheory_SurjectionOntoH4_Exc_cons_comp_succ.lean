-- Prove2me | Theorems.hex_b6.hex_79.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_Exc_cons_comp_succ
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.Exc.cons_comp_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:48:16.506709+00:00
-- url     : https://prove2.me/theorems/b679fa0d-e9f2-5230-b790-35941ac9282d
-- title:
--   Exc: cons comp succ
-- statement:
--   The Exc construction uses the cons comp succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetSystemInjectiveExtension.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetSystemInjectiveExtension.lean#L18-L23

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d0.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemInjectiveExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.Exc
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {ι : Type}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.Exc.cons_comp_succ {n : ℕ} (a : ι) (i : Fin (n + 1) → ι) (k : Fin (n + 1)) :
    (Fin.cons a i : Fin (n + 2) → ι) ∘ k.succ.succAbove = Fin.cons a (i ∘ k.succAbove) := by sorry
