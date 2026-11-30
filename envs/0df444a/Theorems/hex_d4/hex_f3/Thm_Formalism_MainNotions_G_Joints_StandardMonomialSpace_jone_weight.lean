-- Prove2me | Theorems.hex_d4.hex_f3.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_weight
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:32:56.475053+00:00
-- url     : https://prove2.me/theorems/d4f35f7f-7425-533b-aace-ab5e6a605ba2
-- title:
--   Standard Monomial Space: jone weight
-- statement:
--   The Standard Monomial Space construction uses the jone weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2110-L2127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2110-L2127

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}
open Classical

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_weight (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k) (he : Function.Injective e)
    (mm : Fin N × Fin k →₀ ℕ) :
    Finsupp.weight (jone_w LL S e) mm =
      ∑ l, if l ∈ S then (if LL.vec l then (∑ a, (mm (l, e a) : ℤ)) else -∑ a, (mm (l, e a) : ℤ)) else 0 := by sorry
