-- Prove2me | Theorems.hex_a9.hex_2a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_umon
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_umon
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:44:36.759311+00:00
-- url     : https://prove2.me/theorems/a92afb17-bda4-5d1f-80fc-a645c0182fa9
-- title:
--   Standard Monomial Space: jone umon
-- statement:
--   The Standard Monomial Space construction uses the jone umon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2097-L2107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2097-L2107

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_umon (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k) (t : ℤ)
    (u : Module.End Fd (MvPolynomial (Fin N × Fin k) Fd)) (hu : u ∈ Umon (glOpsE Fd LL S e)) :
    ∀ y : MvPolynomial (Fin N × Fin k) Fd, y.IsWeightedHomogeneous (jone_w LL S e) t →
      (u y).IsWeightedHomogeneous (jone_w LL S e) t := by sorry
