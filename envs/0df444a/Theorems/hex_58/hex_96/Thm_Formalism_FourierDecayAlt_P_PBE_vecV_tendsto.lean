-- Prove2me | Theorems.hex_58.hex_96.Thm_Formalism_FourierDecayAlt_P_PBE_vecV_tendsto
-- name    : Formalism.FourierDecayAlt.P.PBE.vecV_tendsto
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:34:48.771895+00:00
-- url     : https://prove2.me/theorems/5896151c-d95f-5852-a01d-0cca5d2a5a5d
-- title:
--   PBE: vec V tendsto
-- statement:
--   The PBE construction uses the vec V tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L244-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L244-L275

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.PBE.vecV_tendsto : ∃ c₃ : ℝ, ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (q : C.LPt) (A : ℝ),
    c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤ A →
    ∀ (H : ℕ → B.Mat k r → (Wq →L[ℂ] Wp)) (H₀ : B.Mat k r → (Wq →L[ℂ] Wp)) (cF : ℝ), 0 ≤ cF →
      (∀ n, ContinuousOn (H n) (B.GPos Bs)) → ContinuousOn H₀ (B.GPos Bs) →
      (∀ n, ∀ g ∈ B.GPos Bs, ‖H n g‖ ≤ cF * B.gN g ^ (-A)) → (∀ g ∈ B.GPos Bs, ‖H₀ g‖ ≤ cF * B.gN g ^ (-A)) →
      (∀ g ∈ B.GPos Bs, Tendsto (fun n => H n g) atTop (𝓝 (H₀ g))) →
      Tendsto (fun n => D.vecV Bs ν' m₀ (H n) q) atTop (𝓝 (D.vecV Bs ν' m₀ H₀ q)) := by sorry
