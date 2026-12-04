-- Prove2me | Theorems.hex_5f.hex_03.Thm_Formalism_L2_Col_GSDBC_Lifts_sum
-- name    : Formalism.L2.Col.GSDBC.Lifts.sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:23:42.328959+00:00
-- url     : https://prove2.me/theorems/5f034f38-0691-504c-a93d-c0c542cea3c4
-- title:
--   Lifts: sum
-- statement:
--   The Lifts construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSSplit.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSSplit.lean#L96-L104

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
open Formalism.L2.Col.GSDBC
variable {b}

theorem Formalism.L2.Col.GSDBC.Lifts.sum {α : Type} (s : Finset α) (c : α → K) {A' : α → Module.End L S'.EqFun} {A : α → Module.End K S.EqFun}
    (hA : ∀ x ∈ s, b.Lifts (A' x) (A x)) : b.Lifts (∑ x ∈ s, ι (c x) • A' x) (∑ x ∈ s, c x • A x) := by sorry
