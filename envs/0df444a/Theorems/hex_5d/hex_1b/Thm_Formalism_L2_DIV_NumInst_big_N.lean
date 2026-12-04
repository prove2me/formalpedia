-- Prove2me | Theorems.hex_5d.hex_1b.Thm_Formalism_L2_DIV_NumInst_big_N
-- name    : Formalism.L2.DIV.NumInst.big_N
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:25:58.693251+00:00
-- url     : https://prove2.me/theorems/5d1b3b5a-e987-53db-af0f-21f2ebadbd41
-- title:
--   Num Inst: big N
-- statement:
--   The Num Inst construction uses the big N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L1075-L1080
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L1075-L1080

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
open Formalism.L2.DIV.NumInst
open Formalism.BasicNotions.Examples₂

theorem Formalism.L2.DIV.NumInst.big_N (j : ℕ) (hj : j ≤ 2) : (numBig.R.N j : ℚ) ≤ 40 := by sorry
