-- Prove2me | Theorems.hex_5b.hex_d4.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_scE_scEI
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.scE_scEI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:03.267134+00:00
-- url     : https://prove2.me/theorems/5bd4d261-8e4e-51c9-8aee-f32d2dcabfa0
-- title:
--   Frame Bound From Bessel Torus: sc E sc EI
-- statement:
--   The Frame Bound From Bessel Torus construction uses the sc E sc EI property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L132-L138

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.scE_scEI (hκ : 0 < κ) (hτ : 0 < τ) (y : EuclideanSpace ℝ (IxE k r)) : scE k r κ τ (scEI k r κ τ y) = y := by sorry
