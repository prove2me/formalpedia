-- Prove2me | Theorems.hex_c0.hex_a4.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_rdV_TI
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.rdV_TI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:07:45.046125+00:00
-- url     : https://prove2.me/theorems/c0a4189f-38a5-53b3-9ba2-46f6d414d642
-- title:
--   Partial Bessel Properness: rd V TI
-- statement:
--   The Partial Bessel Properness construction uses the rd V TI property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L219-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L219-L301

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
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.rdV_TI (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) {Ψ : B.Mat k n → (Wq →L[ℂ] Wp)}
    (hΨ : CkOn ⊤ (GV k n) Ψ) {U : Set (B.Mat k n)} (hv : VanishL Bj e Ψ U) {X : B.Mat k n} (hX : inLie k n X)
    {y : B.Mat k n} (hyU : y ∈ U) (hy : y ∈ GV k n) :
    Integrable (fun x => PBQ.cP Bj x • gI Bj e (RdV X Ψ) x y) (PBQ.muXP Bj) ∧
      RdV X (TI Bj e Ψ) y = TI Bj e (RdV X Ψ) y := by sorry
