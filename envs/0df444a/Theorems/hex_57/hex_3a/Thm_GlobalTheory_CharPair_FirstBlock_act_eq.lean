-- Prove2me | Theorems.hex_57.hex_3a.Thm_GlobalTheory_CharPair_FirstBlock_act_eq
-- name    : GlobalTheory.CharPair.FirstBlock.act_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:08:00.726683+00:00
-- url     : https://prove2.me/theorems/573a42fe-a890-5cad-b612-85350b83175e
-- title:
--   First Block: act eq
-- statement:
--   The First Block construction uses the act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionUpperLeftCommutesEmbedding.lean#L100-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionUpperLeftCommutesEmbedding.lean#L100-L113

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_78.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionUpperLeftCommutesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.FirstBlock
variable {P Q R : ℕ}

theorem GlobalTheory.CharPair.FirstBlock.act_eq (a a' : Fin P) (F : Pol P Q R 0) :
    fockAct1 P Q R 0 (Eab (Sum.inl a) (Sum.inl a')) F =
      rowDer Q R a a' F + (if a = a' then (R : ℂ) / 2 else 0) • F := by sorry
