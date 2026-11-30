-- Prove2me | Theorems.hex_a1.hex_12.Thm_Formalism_MainNotions_LemmaBAlt_hwv_mem
-- name    : Formalism.MainNotions.LemmaBAlt.hwv_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:16:16.46993+00:00
-- url     : https://prove2.me/theorems/a11219d8-d2dd-5f87-a22c-961bcfb4687d
-- title:
--   Lemma BAlt: hwv mem
-- statement:
--   The Lemma BAlt construction uses the hwv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L212-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L212-L227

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

theorem Formalism.MainNotions.LemmaBAlt.hwv_mem [CharZero F] (lam : Fin m → ℤ) (v : MvPolynomial (Fin N × Fin k) F)
    (hv : v ∈ weightSp (glOpsE F LL S e) lam) : v ∈ TotSub F LL S e (∑ a, lam a) := by sorry
