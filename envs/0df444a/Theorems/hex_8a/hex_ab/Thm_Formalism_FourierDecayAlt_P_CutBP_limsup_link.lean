-- Prove2me | Theorems.hex_8a.hex_ab.Thm_Formalism_FourierDecayAlt_P_CutBP_limsup_link
-- name    : Formalism.FourierDecayAlt.P.CutBP.limsup_link
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:18:53.655221+00:00
-- url     : https://prove2.me/theorems/8aab0476-b20a-5fcd-a51d-300dd0b05fd9
-- title:
--   Cut BP: limsup link
-- statement:
--   The Cut BP construction uses the limsup link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermMean.lean#L206-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermMean.lean#L206-L219

import Definitions.hex_e7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermParts
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_80.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AverageOne
import Definitions.hex_70.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanBoundsLimits
import Definitions.hex_7f.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.crystallineComparison Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.limsup_link {α : Type} {F : Filter α} (g : α → ℂ) (m : α → ℂ) (Nk : ℂ → ℂ → ℂ) (σ : ℂ) (κ₁ : ℝ)
    (hκ₁ : 0 ≤ κ₁) (hm : Tendsto m F (𝓝[≠] 0))
    (he : ∀ᶠ x in F, ‖Nk (m x) ((m x)⁻¹ + σ)⁻¹‖ = κ₁ * ‖g x‖) :
    ENNReal.ofReal κ₁ * limsup (fun x => (‖g x‖₊ : ℝ≥0∞)) F ≤
      limsup (fun t : ℂ => (‖Nk t (t⁻¹ + σ)⁻¹‖₊ : ℝ≥0∞)) (𝓝[≠] 0) := by sorry
