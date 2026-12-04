-- Prove2me | Theorems.hex_4f.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScaledCoisometryNorms_sumGram_entries
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms.sumGram_entries
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:46.238054+00:00
-- url     : https://prove2.me/theorems/4f66d498-3271-5b75-bf96-4ac96584f020
-- title:
--   Scaled Coisometry Norms: sum Gram entries
-- statement:
--   The Scaled Coisometry Norms construction uses the sum Gram entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ScaledCoisometryNorms.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ScaledCoisometryNorms.lean#L16-L20

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledCoisometryNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br

theorem GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms.sumGram_entries {K : Type} [Zero K] {N n : ℕ} (hN : N = n + 1) (G' : Matrix (Fin n) (Fin n) K) (g : K) :
    (∀ a b : Fin n, sumGram N G' g (iC hN a) (iC hN b) = G' a b) ∧
      (∀ a : Fin n, sumGram N G' g (iC hN a) (iL hN) = 0 ∧ sumGram N G' g (iL hN) (iC hN a) = 0) ∧
      sumGram N G' g (iL hN) (iL hN) = g := by sorry
