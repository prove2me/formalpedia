-- Prove2me | Theorems.hex_89.hex_c4.Thm_Formalism_MainNotions_DoubleDerivativeSmoothness_double_bound_and_extension_of_smooth
-- name    : Formalism.MainNotions.DoubleDerivativeSmoothness.double_bound_and_extension_of_smooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:49.736454+00:00
-- url     : https://prove2.me/theorems/89c4cc22-a1a5-5497-96aa-b00ae7e886d0
-- title:
--   Double Derivative Smoothness: double bound and extension of smooth
-- statement:
--   The Double Derivative Smoothness construction uses the double bound and extension of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DoubleBoundAndExtensionOfSmooth.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DoubleBoundAndExtensionOfSmooth.lean#L83-L85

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

theorem Formalism.MainNotions.DoubleDerivativeSmoothness.double_bound_and_extension_of_smooth (D : D7) (Ch Cg Cq : ℝ) (h : adm22 D Ch Cg Cq) (hS : DDSteps D Ch Cg Cq) :
    DoubleCosetBesselBound D Ch Cg Cq ∧ ExtSm D Ch Cg Cq := by sorry
