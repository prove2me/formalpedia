-- Prove2me | Theorems.hex_69.hex_91.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_map_cjT_cjIT_smul
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.map_cjT_cjIT_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:09:25.547406+00:00
-- url     : https://prove2.me/theorems/6991b7b8-59b4-5e17-a6fc-ecb21ebbf4b3
-- title:
--   Frame Bound From Bessel Torus: map cj T cj IT smul
-- statement:
--   The Frame Bound From Bessel Torus construction uses the map cj T cj IT smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L17-L22

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.map_cjT_cjIT_smul (hκ : 0 < κ) (hτ : 0 < τ) {α : ℝ} (hα : 0 < α) (μ₁ : Measure (Mt k r)) :
    ENNReal.ofReal α • ((ENNReal.ofReal α)⁻¹ • μ₁.map (cjIT k r κ τ)).map (cjT k r κ τ) = μ₁ := by sorry
