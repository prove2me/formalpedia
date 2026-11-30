-- Prove2me | Theorems.hex_54.hex_b1.Thm_GlobalTheory_HatNF_TaylorMinus_dg_Ahatv
-- name    : GlobalTheory.HatNF.TaylorMinus.dg_Ahatv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:02:07.656149+00:00
-- url     : https://prove2.me/theorems/54b1b3de-71b0-5fdf-970a-243f43d9cc05
-- title:
--   Taylor Minus: dg Ahatv
-- statement:
--   The Taylor Minus construction uses the dg Ahatv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MinusHatsTaylorCoeffLeibnizRule.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MinusHatsTaylorCoeffLeibnizRule.lean#L141-L143

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_bd.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsTaylorCoeffLeibnizRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.TaylorMinus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
variable {L : LevelData A r} {Y : ℂ}

theorem GlobalTheory.HatNF.TaylorMinus.dg_Ahatv : Dg L Y (r + 1) L.Ahatv := by sorry
