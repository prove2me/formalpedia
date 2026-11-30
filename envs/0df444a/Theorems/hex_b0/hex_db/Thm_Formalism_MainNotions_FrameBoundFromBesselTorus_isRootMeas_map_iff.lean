-- Prove2me | Theorems.hex_b0.hex_db.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isRootMeas_map_iff
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.isRootMeas_map_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:21:46.271743+00:00
-- url     : https://prove2.me/theorems/b0db8f68-2e31-5d33-9082-b6110c762b52
-- title:
--   Frame Bound From Bessel Torus: is Root Meas map iff
-- statement:
--   The Frame Bound From Bessel Torus construction uses the is Root Meas map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L149-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L149-L224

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.isRootMeas_map_iff (hκ : 0 < κ) (hτ : 0 < τ) (L L₁ : LocBessel k r) (hz₁ : L₁.z = (τ : ℂ) • L.z)
    (hc₁ : L₁.c = (κ : ℂ) * L.c) (γ : Point ℂ (r + 1)) (g : Mx k r) (μR : Measure (Mt k r)) :
    IsRootMeas L₁ γ (cj k r κ τ g) (ENNReal.ofReal (alphaPt κ τ γ) • μR.map (cjT k r κ τ)) ↔
      IsRootMeas L γ g μR := by sorry
