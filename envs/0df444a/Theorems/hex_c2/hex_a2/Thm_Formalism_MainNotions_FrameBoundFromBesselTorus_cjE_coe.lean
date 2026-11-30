-- Prove2me | Theorems.hex_c2.hex_a2.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cjE_coe
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.cjE_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:58:40.243303+00:00
-- url     : https://prove2.me/theorems/c2a2f7dd-dd52-5ec3-90b9-2de79f933360
-- title:
--   Frame Bound From Bessel Torus: cj E coe
-- statement:
--   The Frame Bound From Bessel Torus construction uses the cj E coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L23-L23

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.cjE_coe (hκ : 0 < κ) (hτ : 0 < τ) : ⇑(cjE (k := k) (r := r) hκ hτ) = cjT k r κ τ := by sorry
