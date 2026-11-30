-- Prove2me | Theorems.hex_99.hex_bd.Thm_GlobalTheory_norm_schwartzJet_le
-- name    : GlobalTheory.norm_schwartzJet_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:58:24.980785+00:00
-- url     : https://prove2.me/theorems/99bd24b2-1598-4b79-adeb-37191c32cfa2
-- title:
--   Global Theory: norm schwartz Jet le
-- statement:
--   The Global Theory construction uses the norm schwartz Jet le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L49-L52

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.norm_schwartzJet_le (K N : ℕ) (f : SchwartzMap V ℂ) :
    ‖schwartzJet K N f‖ ≤ 2 ^ K * (Finset.Iic (K, N)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f := by sorry
