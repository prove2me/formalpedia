-- Prove2me | Theorems.hex_a6.hex_5b.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isHaarOn_map_cjT
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.isHaarOn_map_cjT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:06.994862+00:00
-- url     : https://prove2.me/theorems/a65bb3f2-a165-53d7-be08-3653c7b296e0
-- title:
--   Frame Bound From Bessel Torus: is Haar On map cj T
-- statement:
--   The Frame Bound From Bessel Torus construction uses the is Haar On map cj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L78-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L78-L95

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.isHaarOn_map_cjT (hκ : 0 < κ) (hτ : 0 < τ) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    {μ : Measure (Mt k r)} (h : IsHaarOn (UWset k r z) μ) :
    IsHaarOn (UWset k r ((τ : ℂ) • z)) (μ.map (cjT k r κ τ)) := by sorry
