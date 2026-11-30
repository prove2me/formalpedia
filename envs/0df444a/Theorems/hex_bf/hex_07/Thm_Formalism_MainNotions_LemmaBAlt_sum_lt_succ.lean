-- Prove2me | Theorems.hex_bf.hex_07.Thm_Formalism_MainNotions_LemmaBAlt_sum_lt_succ
-- name    : Formalism.MainNotions.LemmaBAlt.sum_lt_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:22.562766+00:00
-- url     : https://prove2.me/theorems/bf07f109-4104-55e9-8f59-e558b538a932
-- title:
--   Lemma BAlt: sum lt succ
-- statement:
--   The Lemma BAlt construction uses the sum lt succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L236-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L236-L246

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)

theorem Formalism.MainNotions.LemmaBAlt.sum_lt_succ (g : Fin N → ℤ) (l : Fin N) [DecidablePred (· ∈ {j : Fin N | j.val < l.succ.val})]
    [DecidablePred (· ∈ {j : Fin N | j.val < l.castSucc.val})] :
    (∑ j : Fin N, if j ∈ {j : Fin N | j.val < l.succ.val} then g j else 0) =
      (∑ j : Fin N, if j ∈ {j : Fin N | j.val < l.castSucc.val} then g j else 0) + g l := by sorry
