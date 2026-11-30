-- Prove2me | Theorems.hex_7a.hex_ee.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_letter
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_letter
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:44:36.936238+00:00
-- url     : https://prove2.me/theorems/7aee40ad-f268-59fd-9364-0f9bb495f77d
-- title:
--   Standard Monomial Space: jone letter
-- statement:
--   The Standard Monomial Space construction uses the jone letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2193-L2225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2193-L2225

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_letter [CharZero Fd] (LL : Letters (Fin N)) (e : Fin m → Fin k) (he : Function.Injective e)
    (b : Fin N → ℕ) (P : PPath m N LL b) (x : MvPolynomial (Fin N × Fin k) Fd)
    (hx : ∀ i : Fin (N + 1), x ∈ isoSub (glOpsE Fd LL {j | j.val < i.val} e) (P.mu i)) :
    ∀ mm ∈ x.support, ∀ i : Fin N, ∑ a, mm (i, e a) = b i := by sorry
