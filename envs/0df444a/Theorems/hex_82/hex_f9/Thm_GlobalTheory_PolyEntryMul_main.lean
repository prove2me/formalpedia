-- Prove2me | Theorems.hex_82.hex_f9.Thm_GlobalTheory_PolyEntryMul_main
-- name    : GlobalTheory.PolyEntryMul.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:48.185504+00:00
-- url     : https://prove2.me/theorems/82f9edcd-fb3c-4f84-be89-8164aa04d462
-- title:
--   Poly Entry Mul: main
-- statement:
--   The Poly Entry Mul construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyEntriesConjLeftRightMul.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyEntriesConjLeftRightMul.lean#L36-L52

import Mathlib
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.PolyEntryMul

theorem GlobalTheory.PolyEntryMul.main : ∀ (n : ℕ) (a b : Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ), ∃ Q : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ, Q.totalDegree ≤ P.totalDegree ∧ ∀ g : Matrix (Fin n) (Fin n) ℂ, MvPolynomial.eval (Sum.elim (fun z : Fin n × Fin n => (a * g * b) z.1 z.2) (fun z : Fin n × Fin n => star ((a * g * b) z.1 z.2))) P = MvPolynomial.eval (Sum.elim (fun z : Fin n × Fin n => (g) z.1 z.2) (fun z : Fin n × Fin n => star ((g) z.1 z.2))) Q := by sorry
