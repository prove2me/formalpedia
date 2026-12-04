-- Prove2me | Theorems.hex_4a.hex_94.Thm_Formalism_L2_DIV_NumDatum_sum_phPad
-- name    : Formalism.L2.DIV.NumDatum.sum_phPad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:25:24.967554+00:00
-- url     : https://prove2.me/theorems/4a9454ef-d214-574b-b7eb-ddef760486e1
-- title:
--   Num Datum: sum ph Pad
-- statement:
--   The Num Datum construction uses the sum ph Pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L341-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L341-L351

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

theorem Formalism.L2.DIV.NumDatum.sum_phPad (δ : Code N) {j : ℕ} (hj : j ≤ N.R.m + 1) (z : RPl N.R) :
    ∑ i, ph (N.nuPad δ j z i) = ∑ i ∈ Finset.range (N.R.N (j - 1)), ph ((N.nu δ j z i : ℚ) : ℝ) := by sorry
