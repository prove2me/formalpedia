-- Prove2me | Theorems.hex_4b.hex_be.Thm_P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_use__093cc1504084
-- name    : P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_use__093cc1504084
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:13.610107+00:00
-- url     : https://prove2.me/theorems/4bbe933a-7fb2-50f9-84c7-2ee44377367f
-- title:
--   P2 M Formalism Main Notions Frame Bound From Bessel Torus use  093cc1504084: P2 M Formalism Main Notions Frame Bound From Bessel Torus use  093cc1504084
-- statement:
--   The P2 M Formalism Main Notions Frame Bound From Bessel Torus use  093cc1504084 construction uses the P2 M Formalism Main Notions Frame Bound From Bessel Torus use  093cc1504084 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L27-L32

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

theorem P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_use__093cc1504084 (hκ : 0 < κ) (hτ : 0 < τ) {α : ℝ} (hα : 0 < α) (ν₁ : Measure (PairSp k r)) :
    (ENNReal.ofReal α)⁻¹ • (ENNReal.ofReal α • ν₁.map (phiPI k r κ τ)).map (phiP k r κ τ) = ν₁ := by sorry

alias «Formalism».«MainNotions».«FrameBoundFromBesselTorus».«use₉» := P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_use__093cc1504084
