-- Prove2me | Theorems.hex_ab.hex_7d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_jacBig_one
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.jacBig_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:27:40.555267+00:00
-- url     : https://prove2.me/theorems/ab7d4279-f87b-5dfb-b43f-a35a28a51230
-- title:
--   Frame Bound From Bessel Torus: jac Big one
-- statement:
--   The Frame Bound From Bessel Torus construction uses the jac Big one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameFactorGe.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameFactorGe.lean#L51-L54

import Definitions.hex_5a.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BcWeightEqZeroOf
import Definitions.hex_97.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFactorGe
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
variable {r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.jacBig_one (τ : ℝ) : jacBig r 1 τ = τ ^ (4 * (r + 1)) := by sorry
