-- Prove2me | Theorems.hex_b9.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_Br_norm_one_of_pow
-- name    : Formalism.L2.GlobalTheoryTheory.Br.norm_one_of_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:18:01.378698+00:00
-- url     : https://prove2.me/theorems/b97891ee-7411-5e7a-809e-0d3609c3529f
-- title:
--   Br: norm one of pow
-- statement:
--   The Br construction uses the norm one of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L44-L50

import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_fc.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.norm_one_of_pow {K : Type} [Field K] (j s : K →+* ℂ) (a : K) (k : ℕ) (hk : 0 < k) (h : (j a) ^ k = 1) :
    ‖s a‖ = 1 := by sorry
