-- Prove2me | Theorems.hex_b0.hex_1d.Thm_GlobalTheory_T_theta_integral_linear_in_polynomial
-- name    : GlobalTheory.T.theta_integral_linear_in_polynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:06:50.977439+00:00
-- url     : https://prove2.me/theorems/b01d273d-5fa6-5347-9fc9-4e2a8a578942
-- title:
--   T: theta integral linear in polynomial
-- statement:
--   The T construction uses the theta integral linear in polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralLinearInPolynomialStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralLinearInPolynomialStatement.lean#L6-L10

import Mathlib
import Definitions.hex_33.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearInPolynomial
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_9a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearInPolynomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_integral_linear_in_polynomial : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    GlobalTheory.ThK.KP → IsTriple B G X om om' →
      ∃ L : GlobalTheory.ThK.PolData B G.M →ₗ[ℂ] (UA σ G.W.J → ℂ), ∀ Φ : GlobalTheory.ThK.PolData B G.M, L Φ = G.M.I om Φ := by sorry
