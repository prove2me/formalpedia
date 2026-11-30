-- Prove2me | Theorems.hex_b8.hex_6f.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_pairMeas_eq_map
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.pairMeas_eq_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:07.604703+00:00
-- url     : https://prove2.me/theorems/b86fbc28-704c-562d-9282-06be5d59a122
-- title:
--   Frame Bound From Bessel Torus: pair Meas eq map
-- statement:
--   The Frame Bound From Bessel Torus construction uses the pair Meas eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L100-L110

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.pairMeas_eq_map (L L₁ : LocBessel k r) (hW : L₁.μW = L.μW.map (cjT k r κ τ))
    (hW' : L₁.μW' = L.μW'.map (cjT k r κ τ)) (hN : L₁.μN = L.μN.map (cjT k r κ τ)) :
    pairMeas L₁ = (pairMeas L).map (phiP k r κ τ) := by sorry
