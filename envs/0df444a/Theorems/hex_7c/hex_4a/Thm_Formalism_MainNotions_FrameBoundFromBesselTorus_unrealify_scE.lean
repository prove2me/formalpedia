-- Prove2me | Theorems.hex_7c.hex_4a.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_unrealify_scE
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.unrealify_scE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:59:00.435123+00:00
-- url     : https://prove2.me/theorems/7c4ad0b4-c44e-54b6-959e-c97c1d5ab34b
-- title:
--   Frame Bound From Bessel Torus: unrealify sc E
-- statement:
--   The Frame Bound From Bessel Torus construction uses the unrealify sc E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L140-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L140-L144

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.unrealify_scE (y : EuclideanSpace ℝ (IxE k r)) :
    unrealify (scE k r κ τ y) = cj k r κ τ (unrealify y) := by sorry
