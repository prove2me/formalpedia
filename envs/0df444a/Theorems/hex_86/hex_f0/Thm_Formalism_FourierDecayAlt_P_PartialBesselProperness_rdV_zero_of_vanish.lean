-- Prove2me | Theorems.hex_86.hex_f0.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_rdV_zero_of_vanish
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.rdV_zero_of_vanish
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:09:44.109563+00:00
-- url     : https://prove2.me/theorems/86f0185b-2aeb-5fe3-a295-a4028b3003d3
-- title:
--   Partial Bessel Properness: rd V zero of vanish
-- statement:
--   The Partial Bessel Properness construction uses the rd V zero of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L177-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L177-L181

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX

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

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.rdV_zero_of_vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ψ : B.Mat k n → E}
    {s : B.Mat k n} {V : Set (B.Mat k n)} (hV : IsOpen V) (h : ∀ g ∈ V, g ∈ B.GV k n → Ψ (s * g) = 0)
    {g : B.Mat k n} (hg : g ∈ V) (hgG : g ∈ B.GV k n) {X : B.Mat k n} (hX : inLie k n X) : RdV X Ψ (s * g) = 0 := by sorry
