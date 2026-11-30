-- Prove2me | Theorems.hex_89.hex_02.Thm_GlobalTheory_ShNums_pow_six_le_exp
-- name    : GlobalTheory.ShNums.pow_six_le_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:28:43.143865+00:00
-- url     : https://prove2.me/theorems/890223f9-78b9-44d6-9030-7b19bc4b3c9d
-- title:
--   Sh Nums: pow six le exp
-- statement:
--   The Sh Nums construction uses the pow six le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ScaleFamilySizeRelationsEventually.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ScaleFamilySizeRelationsEventually.lean#L9-L25

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_6a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleFamilySizeRelationsEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ShNums

theorem GlobalTheory.ShNums.pow_six_le_exp {eps : ℝ} (he : 0 < eps) :
    ∃ x0 : ℝ, ∀ x ≥ x0, 4 ≤ x ∧ x ^ 6 ≤ Real.exp (x ^ (eps / 3)) := by sorry
