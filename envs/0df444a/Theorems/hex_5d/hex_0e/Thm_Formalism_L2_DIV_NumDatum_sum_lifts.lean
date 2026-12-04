-- Prove2me | Theorems.hex_5d.hex_0e.Thm_Formalism_L2_DIV_NumDatum_sum_lifts
-- name    : Formalism.L2.DIV.NumDatum.sum_lifts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:22:09.473521+00:00
-- url     : https://prove2.me/theorems/5d0e3af4-9ff2-5afd-8917-cb4392a97260
-- title:
--   Num Datum: sum lifts
-- statement:
--   The Num Datum construction uses the sum lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L111-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L111-L120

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
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)

theorem Formalism.L2.DIV.NumDatum.sum_lifts (F : ℕ → ℝ) {J : Type} [Fintype J] (eJ : J ≃ Fin N.R.m) :
    ∑ j : J, F ((eJ j).1 + 1) = ∑ l ∈ N.lifts, F l := by sorry
