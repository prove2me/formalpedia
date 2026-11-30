-- Prove2me | Theorems.hex_be.hex_fb.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_prime_sum_facts_along_family
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.prime_sum_facts_along_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:45:43.227574+00:00
-- url     : https://prove2.me/theorems/befb2b69-52d2-569d-b6da-a88dc545d169
-- title:
--   G5: prime sum facts along family
-- statement:
--   The G5 construction uses the prime sum facts along family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeSumNumericFacts.lean#L408-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeSumNumericFacts.lean#L408-L425

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_7a.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NinthBoundArithB
import Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.prime_sum_facts_along_family {eps : ℝ} (Fm : FamP eps) (K : Consts) (hK : K.Nonneg) (C31 Ce Cm : ℝ) (C : ℝ)
    (hC : 0 ≤ C) (X : ∀ x (i : Fm.Ix x), Inst (Fm.D x i) (Fm.L x i)) (Y : ∀ x (i : Fm.Ix x), LatInst (Fm.D x i))
    (hA : AdmFam Fm K X Y C31 Ce Cm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      PrimeSumNumericFacts (Fm.D x i) (Fm.L x i) K C ((Fm.L x i).sc.b ^ (x ^ (-(eps / 2)))) := by sorry
