-- Prove2me | Theorems.hex_72.hex_5c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_map_haarLie_N
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.map_haarLie_N
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:09:29.68096+00:00
-- url     : https://prove2.me/theorems/725ca92a-3970-4271-8c47-b11ca1b1a637
-- title:
--   Frame Bound From Bessel Torus: map haar Lie N
-- statement:
--   The Frame Bound From Bessel Torus construction uses the map haar Lie N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L256-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L256-L269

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.map_haarLie_N (hκ : 0 < κ) (hτ : 0 < τ) (κN : ENNReal) :
    (haarLie (Nset k r) κN).map (cjT k r κ τ) =
      haarLie (Nset k r) (κN * ENNReal.ofReal (deltaN k r κ τ)) := by sorry
