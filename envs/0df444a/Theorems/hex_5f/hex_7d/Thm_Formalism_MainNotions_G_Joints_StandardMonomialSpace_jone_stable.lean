-- Prove2me | Theorems.hex_5f.hex_7d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_stable
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:44:36.867947+00:00
-- url     : https://prove2.me/theorems/5f7d1ff0-f470-5d4b-a6fc-daff461a63df
-- title:
--   Standard Monomial Space: jone stable
-- statement:
--   The Standard Monomial Space construction uses the jone stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2078-L2095
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2078-L2095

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_stable (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k) (a b : Fin m)
    (φ : MvPolynomial (Fin N × Fin k) Fd) (t : ℤ) (h : φ.IsWeightedHomogeneous (jone_w LL S e) t) :
    (glOpsE Fd LL S e a b φ).IsWeightedHomogeneous (jone_w LL S e) t := by sorry
