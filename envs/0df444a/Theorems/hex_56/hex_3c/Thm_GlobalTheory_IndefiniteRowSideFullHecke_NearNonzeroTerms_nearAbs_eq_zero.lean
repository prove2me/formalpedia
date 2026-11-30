-- Prove2me | Theorems.hex_56.hex_3c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NearNonzeroTerms_nearAbs_eq_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:29.105031+00:00
-- url     : https://prove2.me/theorems/563c56c5-e76e-5996-8de6-1323c75c4df0
-- title:
--   Near Nonzero Terms: near Abs eq zero
-- statement:
--   The Near Nonzero Terms construction uses the near Abs eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/NearNonzeroTerms.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/NearNonzeroTerms.lean#L31-L34

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_NearNonzeroTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms
open Formalism.MainNotions.S GlobalTheory.Count
variable (B : RowsAut)

theorem GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs_eq_zero (d : InfinitePlace B.I.F → ℝ) (x : B.I.GA)
    (h : ∀ γ, IsNear B d (epN B) x γ → γ = 1) : nearAbs B d x = 0 := by sorry
