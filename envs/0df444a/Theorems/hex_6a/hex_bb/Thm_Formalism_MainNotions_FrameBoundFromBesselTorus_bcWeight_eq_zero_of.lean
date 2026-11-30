-- Prove2me | Theorems.hex_6a.hex_bb.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_bcWeight_eq_zero_of
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.bcWeight_eq_zero_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:07.759923+00:00
-- url     : https://prove2.me/theorems/6abbec70-ecd5-40c1-9383-9a50c4b37370
-- title:
--   Frame Bound From Bessel Torus: bc Weight eq zero of
-- statement:
--   The Frame Bound From Bessel Torus construction uses the bc Weight eq zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BcWeightEqZeroOf.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BcWeightEqZeroOf.lean#L104-L115

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_5a.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BcWeightEqZeroOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.bcWeight_eq_zero_of {T T' : ℝ} (hk : 2 ≤ k) (p : (Fin r → ℂ) × ℂ)
    (h : ¬ ((∀ a, p.1 a ≠ 0) ∧ T * T' < Complex.normSq p.2)) : bcWeight k r T T' p = 0 := by sorry
