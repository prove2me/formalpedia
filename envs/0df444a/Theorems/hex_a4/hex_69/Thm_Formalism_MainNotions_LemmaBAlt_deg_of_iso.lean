-- Prove2me | Theorems.hex_a4.hex_69.Thm_Formalism_MainNotions_LemmaBAlt_deg_of_iso
-- name    : Formalism.MainNotions.LemmaBAlt.deg_of_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:48:15.102947+00:00
-- url     : https://prove2.me/theorems/a46990c6-904b-58d0-ad2c-27d7a4c9e173
-- title:
--   Lemma BAlt: deg of iso
-- statement:
--   The Lemma BAlt construction uses the deg of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L248-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L248-L267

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

theorem Formalism.MainNotions.LemmaBAlt.deg_of_iso [CharZero F] (he : Function.Injective e) (lam : Fin (N + 1) → Fin m → ℤ)
    (x : MvPolynomial (Fin N × Fin k) F)
    (hx : ∀ i : Fin (N + 1), x ∈ isoSub (glOpsE F LL {j | j.val < i.val} e) (lam i))
    (mm : Fin N × Fin k →₀ ℕ) (hmm : mm ∈ x.support) (l : Fin N) :
    (∑ a, (if LL.vec l then (mm (l, e a) : ℤ) else -(mm (l, e a) : ℤ))) =
      ∑ a, lam l.succ a - ∑ a, lam l.castSucc a := by sorry
