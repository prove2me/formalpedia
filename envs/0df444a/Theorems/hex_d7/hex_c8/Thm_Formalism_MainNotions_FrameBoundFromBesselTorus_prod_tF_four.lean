-- Prove2me | Theorems.hex_d7.hex_c8.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_prod_tF_four
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.prod_tF_four
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:56:09.503537+00:00
-- url     : https://prove2.me/theorems/d7c85b43-318a-5636-a619-bb194cda5302
-- title:
--   Frame Bound From Bessel Torus: prod t F four
-- statement:
--   The Frame Bound From Bessel Torus construction uses the prod t F four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RatioInvLeFrameFactor.lean#L95-L99

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.prod_tF_four : ∏ a : Fin (r + 1), tF r κ τ a ^ 4 = τ ^ (4 * (r + 1)) * κ ^ (2 * r * (r + 1)) := by sorry
