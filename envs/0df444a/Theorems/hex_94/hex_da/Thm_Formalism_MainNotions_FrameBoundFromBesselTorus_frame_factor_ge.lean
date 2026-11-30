-- Prove2me | Theorems.hex_94.hex_da.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_frame_factor_ge
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.frame_factor_ge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:27:40.705575+00:00
-- url     : https://prove2.me/theorems/94da4c16-f1ec-5e98-8830-35e39a901832
-- title:
--   Frame Bound From Bessel Torus: frame factor ge
-- statement:
--   The Frame Bound From Bessel Torus construction uses the frame factor ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameFactorGe.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameFactorGe.lean#L13-L49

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.frame_factor_ge (hκ : 0 < κ) (hτ : 0 < τ) (A A₁ : (Fin r → ℂ) × ℂ → ENNReal) (K F : ℝ) (hK : 0 < K)
    (hF : 0 ≤ F)
    (h1 : ∀ p, A₁ (sBig r κ τ p) ≤ ENNReal.ofReal (K * F) * A p)
    (h2 : ∀ p, ENNReal.ofReal K * A p ≤ ENNReal.ofReal F * A₁ (sBig r κ τ p))
    (hint : ∫⁻ p, A₁ p = ENNReal.ofReal K * ∫⁻ p, A p) (h0 : ∫⁻ p, A p ≠ 0) (htop : ∫⁻ p, A p ≠ ⊤) :
    jacBig r κ τ ≤ F ∧ 1 ≤ jacBig r κ τ * F := by sorry
