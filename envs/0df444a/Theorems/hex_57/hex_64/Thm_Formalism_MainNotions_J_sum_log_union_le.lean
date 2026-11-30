-- Prove2me | Theorems.hex_57.hex_64.Thm_Formalism_MainNotions_J_sum_log_union_le
-- name    : Formalism.MainNotions.J.sum_log_union_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:13:48.990565+00:00
-- url     : https://prove2.me/theorems/57646cbb-89f6-593d-b0de-b974fda35084
-- title:
--   J: sum log union le
-- statement:
--   The J construction uses the sum log union le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L316-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L316-L322

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN

theorem Formalism.MainNotions.J.sum_log_union_le (A B : Finset ℕ) :
    ∑ p ∈ A ∪ B, Real.log (p : ℝ) ≤ ∑ p ∈ A, Real.log (p : ℝ) + ∑ p ∈ B, Real.log (p : ℝ) := by sorry
