-- Prove2me | Theorems.hex_ac.hex_18.Thm_PI_TwistedEisensteinNonvanishing_W_sum_stab
-- name    : PI.TwistedEisensteinNonvanishing.W.sum_stab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:29:43.632412+00:00
-- url     : https://prove2.me/theorems/ac189a85-a31f-4bb2-8fd5-206c2076b718
-- title:
--   W: sum stab
-- statement:
--   The W construction uses the sum stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedEisensteinCoset/SumSliceEq.lean#L80-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedEisensteinCoset/SumSliceEq.lean#L80-L128

import Definitions.hex_59.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_WeightedSumScaling
import Definitions.hex_6a.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_SumSliceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open PI PI.TwistedEisensteinNonvanishing PI.TwistedEisensteinNonvanishing.W
open Loc LocE Function
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)} (hN : NTAll) (hp : (Ideal.absNorm P.asIdeal).Prime)
    (hq : ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (hK : ((qOf P : ℕ) : K) ≠ 0)
include hN hp hq

theorem PI.TwistedEisensteinNonvanishing.W.sum_stab {ι : Type} [Fintype ι] [DecidableEq ι] {a b A B : ℕ} (hA : a ≤ A) (hB : b ≤ B)
    {H : (ι → E) → K} (hH : Good P a b H) :
    ∑ t ∈ Fintype.piFinset (fun _ : ι => valsQ E (qOf P) A B), H t =
      ((qOf P ^ (B - b) : ℕ) : K) ^ Fintype.card ι *
        ∑ t ∈ Fintype.piFinset (fun _ : ι => valsQ E (qOf P) a b), H t := by sorry
