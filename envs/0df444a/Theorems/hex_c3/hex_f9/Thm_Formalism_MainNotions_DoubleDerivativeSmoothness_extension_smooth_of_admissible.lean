-- Prove2me | Theorems.hex_c3.hex_f9.Thm_Formalism_MainNotions_DoubleDerivativeSmoothness_extension_smooth_of_admissible
-- name    : Formalism.MainNotions.DoubleDerivativeSmoothness.extension_smooth_of_admissible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:21:21.995131+00:00
-- url     : https://prove2.me/theorems/c3f9d18c-a1eb-5ac7-ad69-8716ea69b1dc
-- title:
--   Double Derivative Smoothness: extension smooth of admissible
-- statement:
--   The Double Derivative Smoothness construction uses the extension smooth of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DoubleBoundAndExtensionOfSmooth.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DoubleBoundAndExtensionOfSmooth.lean#L71-L74

import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DoubleDerivativeSmoothness
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄

theorem Formalism.MainNotions.DoubleDerivativeSmoothness.extension_smooth_of_admissible (D : D7) (Ch Cg Cq : ℝ) (h : adm22 D Ch Cg Cq) : ExtSm D Ch Cg Cq := by sorry
