-- Prove2me | Theorems.hex_c4.hex_f4.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_ceil_le_of_geR
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.ceil_le_of_geR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:46:30.857689+00:00
-- url     : https://prove2.me/theorems/c4f4cf16-a0c8-5920-a042-6adfac1ec806
-- title:
--   Standard Monomial Space: ceil le of ge R
-- statement:
--   The Standard Monomial Space construction uses the ceil le of ge R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L947-L950
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L947-L950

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.ceil_le_of_geR {v : WithTop ℤ} {t : ℝ} (h : geR v t) : ((⌈t⌉ : ℤ) : WithTop ℤ) ≤ v := by sorry
