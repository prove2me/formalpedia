-- Prove2me | Theorems.hex_6d.hex_36.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_img_cpt
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.img_cpt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:59:53.814413+00:00
-- url     : https://prove2.me/theorems/6d366982-726e-5bc9-8bb1-01f16e806b01
-- title:
--   Partial Bessel Properness: img cpt
-- statement:
--   The Partial Bessel Properness construction uses the img cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L160-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L160-L170

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.img_cpt (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) {K : Set (PBQ.XP k p ρ)} (hK : IsCompact K)
    {Kc : Set (B.Mat k n)} (hKc : IsCompact Kc) (hKcG : Kc ⊆ B.GV k n) :
    ∃ S : Set (B.Mat k n), IsCompact S ∧ S ⊆ B.GV k n ∧
      ∀ x ∈ K, PBQ.GoodP Bj x → ∀ g ∈ Kc, sE Bj e x * g ∈ S := by sorry
