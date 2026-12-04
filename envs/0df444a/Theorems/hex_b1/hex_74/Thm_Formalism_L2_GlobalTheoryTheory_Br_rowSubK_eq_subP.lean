-- Prove2me | Theorems.hex_b1.hex_74.Thm_Formalism_L2_GlobalTheoryTheory_Br_rowSubK_eq_subP
-- name    : Formalism.L2.GlobalTheoryTheory.Br.rowSubK_eq_subP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:17:56.271794+00:00
-- url     : https://prove2.me/theorems/b1749cf8-bcbb-5c30-a2fa-bb6c310ef7ac
-- title:
--   Br: row Sub K eq sub P
-- statement:
--   The Br construction uses the row Sub K eq sub P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L18-L18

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

theorem Formalism.L2.GlobalTheoryTheory.Br.rowSubK_eq_subP (o : ι → Matrix (Fin n) (Fin n) ℂ) : rowSubK o = subP o := by sorry
