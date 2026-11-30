-- Prove2me | Theorems.hex_aa.hex_2d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_star_vecMul_dM
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.star_vecMul_dM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:31:14.143398+00:00
-- url     : https://prove2.me/theorems/aa2da27f-800b-54fd-86b2-fbad0b083687
-- title:
--   Frame Bound From Bessel Torus: star vec Mul d M
-- statement:
--   The Frame Bound From Bessel Torus construction uses the star vec Mul d M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L29-L32

import Definitions.hex_be.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TrD
import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.star_vecMul_dM (v : Fin (2 * r + k + 1) → ℂ) : star v ᵥ* dM k r κ τ = star (dM k r κ τ *ᵥ v) := by sorry
