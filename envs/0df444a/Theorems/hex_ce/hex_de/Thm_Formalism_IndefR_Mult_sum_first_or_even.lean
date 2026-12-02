-- Prove2me | Theorems.hex_ce.hex_de.Thm_Formalism_IndefR_Mult_sum_first_or_even
-- name    : Formalism.IndefR.Mult.sum_first_or_even
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:44:48.987224+00:00
-- url     : https://prove2.me/theorems/cedecc09-2615-5726-8d6b-39e182d0ce0c
-- title:
--   Mult: sum first or even
-- statement:
--   The Mult construction uses the sum first or even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L49-L59

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Mult.sum_first_or_even (K c : ℕ) :
    ∑ i ∈ Finset.range (K + 2 * c), (if i < K ∨ Even (i - K) then 1 else 0) = K + c := by sorry
