-- Prove2me | Theorems.hex_76.hex_b5.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isOrbQuot_map_iff
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.isOrbQuot_map_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:19.203925+00:00
-- url     : https://prove2.me/theorems/76b565cf-93ea-589c-b3d4-e2544fbd4533
-- title:
--   Frame Bound From Bessel Torus: is Orb Quot map iff
-- statement:
--   The Frame Bound From Bessel Torus construction uses the is Orb Quot map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L46-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L46-L80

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.isOrbQuot_map_iff (hκ : 0 < κ) (hτ : 0 < τ) (L L₁ : LocBessel k r)
    (hP : pairMeas L₁ = (pairMeas L).map (phiP k r κ τ))
    (g : Mx k r) (μR : Measure (Mt k r)) (ν : Measure (PairSp k r)) {α : ℝ} (hα : 0 < α) :
    IsOrbQuot L₁ (cj k r κ τ g) (ENNReal.ofReal α • μR.map (cjT k r κ τ))
        ((ENNReal.ofReal α)⁻¹ • ν.map (phiP k r κ τ)) ↔ IsOrbQuot L g μR ν := by sorry
