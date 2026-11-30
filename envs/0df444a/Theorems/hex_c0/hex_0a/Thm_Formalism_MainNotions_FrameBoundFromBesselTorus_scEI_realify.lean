-- Prove2me | Theorems.hex_c0.hex_0a.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_scEI_realify
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.scEI_realify
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:02.837891+00:00
-- url     : https://prove2.me/theorems/c00a33fc-8c9c-5ae7-9594-405cc2bc441a
-- title:
--   Frame Bound From Bessel Torus: sc EI realify
-- statement:
--   The Frame Bound From Bessel Torus construction uses the sc EI realify property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L152-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L152-L157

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.scEI_realify (X : Mx k r) :
    scEI k r κ τ ((WithLp.equiv 2 _).symm (realifyFun X)) =
      (WithLp.equiv 2 _).symm (realifyFun (cjI k r κ τ X)) := by sorry
