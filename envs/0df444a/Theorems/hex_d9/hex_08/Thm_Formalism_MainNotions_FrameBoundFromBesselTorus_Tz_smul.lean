-- Prove2me | Theorems.hex_d9.hex_08.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_Tz_smul
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.Tz_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:07:47.878818+00:00
-- url     : https://prove2.me/theorems/d9085e41-0916-5edb-95ce-22af086bbb19
-- title:
--   Frame Bound From Bessel Torus: Tz smul
-- statement:
--   The Frame Bound From Bessel Torus construction uses the Tz smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L102-L107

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.Tz_smul (z : Fin (2 * r + k + 1) → ℂ) (t : ℝ) : Tz k r ((t : ℂ) • z) = t ^ 2 * Tz k r z := by sorry
