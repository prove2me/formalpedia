-- Prove2me | Theorems.hex_b6.hex_74.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_orbSq_trDat
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.orbSq_trDat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:35:46.057128+00:00
-- url     : https://prove2.me/theorems/b674d091-87d7-566f-ad83-eb72d1678821
-- title:
--   Frame Bound From Bessel Torus: orb Sq tr Dat
-- statement:
--   The Frame Bound From Bessel Torus construction uses the orb Sq tr Dat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/IsPtRepTrDat.lean#L95-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/IsPtRepTrDat.lean#L95-L147

import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
import Definitions.hex_81.hex_5f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockExponentKappaIdentity
import Definitions.hex_97.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFactorGe
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_b9.hex_ce.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPtRepTrDat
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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.orbSq_trDat (hκ : 0 < κ) (hτ : 0 < τ) (L : LocBessel k r) (F F₁ : Mx k r → (L.Wq →L[ℂ] L.Wp))
    (γ : Point ℂ (r + 1)) (C : ℂ)
    (hO : ∀ (g : Mx k r) (μR : Measure (Mt k r)) (ν : Measure (PairSp k r)), IsPtRep L γ g → IsRelStab L g →
      IsRootMeas L γ g μR → IsOrbQuot L g μR ν →
      OrbInt L (fun x => F₁ (cj k r κ τ x)) g ν = C • OrbInt L F g ν) :
    orbSq (trDat L κ τ hκ hτ) F₁ (ptTr κ τ hκ hτ γ) =
      ENNReal.ofReal ((alphaPt κ τ γ)⁻¹ ^ 2 * ‖C‖ ^ 2) * orbSq L F γ := by sorry
