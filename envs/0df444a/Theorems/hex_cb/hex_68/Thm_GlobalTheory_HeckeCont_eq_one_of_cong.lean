-- Prove2me | Theorems.hex_cb.hex_68.Thm_GlobalTheory_HeckeCont_eq_one_of_cong
-- name    : GlobalTheory.HeckeCont.eq_one_of_cong
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:58:06.955288+00:00
-- url     : https://prove2.me/theorems/cb6898b3-c029-5c07-822f-5c9e6e324fe5
-- title:
--   Hecke Cont: eq one of cong
-- statement:
--   The Hecke Cont construction uses the eq one of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCongruenceHeckeCharacterBoundedLevelTrivia.lean#L24-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCongruenceHeckeCharacterBoundedLevelTrivia.lean#L24-L50

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_80.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceHeckeCharacterBoundedLevelTrivia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.HeckeCont
open Formalism.L2.Host GlobalTheory.Mem.Col2.SplitChar

theorem GlobalTheory.HeckeCont.eq_one_of_cong : ∀ (D : D7) (χ : HChar D.host.E) (S : Finset ℕ) (k : ℕ), (∀ q ∈ S, q.Prime) → (∀ v, χ.UnrAt v ∨ ∃ q ∈ S, Formalism.L2.Host.OverP D.host q v ∧ χ.LevelLe v k) → ∃ m : ℕ, 0 < m ∧ ∀ u, IntU D u → (∃ s ∈ OhE D, (u : AE D) - 1 = (m : AE D) * s) → χ.1 (finIdl D u) = 1 := by sorry
