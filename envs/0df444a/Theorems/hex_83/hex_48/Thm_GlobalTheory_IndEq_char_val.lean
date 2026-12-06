-- Prove2me | Theorems.hex_83.hex_48.Thm_GlobalTheory_IndEq_char_val
-- name    : GlobalTheory.IndEq.char_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:56.349896+00:00
-- url     : https://prove2.me/theorems/83485903-4bcc-5311-9707-1f133f0fb966
-- title:
--   Ind Eq: char val
-- statement:
--   The Ind Eq construction uses the char val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedTwoBlockEquiv.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedTwoBlockEquiv.lean#L22-L33

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_e8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.IndEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndEq.char_val (b : Fin 2 → ℕ) (χ : Fin 2 → kˣ →* ℂˣ) (m : Levi k (fun j : Fin 2 => Fin (b j))) :
    (deltaHalf k _ m : ℂ) * (pairChar k b χ m : ℂ) =
      (χ 0 (gdet (m 0)) : ℂ) * χ 1 (gdet (m 1)) * apow (gdet (m 0)) ((b 1 : ℂ) / 2) *
        apow (gdet (m 1)) (-(b 0 : ℂ) / 2) := by sorry
