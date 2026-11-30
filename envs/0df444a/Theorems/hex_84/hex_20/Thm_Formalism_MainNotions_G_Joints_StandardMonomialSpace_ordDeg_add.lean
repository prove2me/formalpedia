-- Prove2me | Theorems.hex_84.hex_20.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_ordDeg_add
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.ordDeg_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:43:14.36242+00:00
-- url     : https://prove2.me/theorems/8420cc40-fd34-555f-8244-c824732eb623
-- title:
--   Standard Monomial Space: ord Deg add
-- statement:
--   The Standard Monomial Space construction uses the ord Deg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1028-L1031
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1028-L1031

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
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.ordDeg_add {K : ℕ} (m1 m2 : ℤ × Fin (r + K) →₀ ℕ) (x : ℤ) :
    ordDeg (m1 + m2) x = ordDeg m1 x + ordDeg m2 x := by sorry
