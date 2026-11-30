-- Prove2me | Theorems.hex_b1.hex_77.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_shear
-- name    : Formalism.FourierDecayAlt.P.HermitianFormFactor.shear
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T16:15:32.780807+00:00
-- url     : https://prove2.me/theorems/b177f9f4-97ba-4a91-8e68-e47c1811996f
-- title:
--   Hermitian Form Factor: shear
-- statement:
--   The Hermitian Form Factor construction uses the shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormFactor.lean#L892-L900
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormFactor.lean#L892-L900

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal ComplexOrder
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HermitianFormFactor
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]

theorem Formalism.FourierDecayAlt.P.HermitianFormFactor.shear (B : Matrix P Q ℂ) (G₀ : (Q → Q → ℂ) → ℝ≥0∞) (hG : Measurable G₀)
    (h0 : ∀ T : Matrix Q Q ℂ, ¬ T.PosDef → G₀ T = 0) :
    ∫⁻ X : Q → Q → ℂ, G₀ ((cm X)ᴴ * cm X - Bᴴ * B) = ∫⁻ X : Q → Q → ℂ, G₀ ((cm X)ᴴ * cm X) := by sorry
