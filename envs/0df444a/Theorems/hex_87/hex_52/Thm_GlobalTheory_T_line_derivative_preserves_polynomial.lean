-- Prove2me | Theorems.hex_87.hex_52.Thm_GlobalTheory_T_line_derivative_preserves_polynomial
-- name    : GlobalTheory.T.line_derivative_preserves_polynomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:18:08.381455+00:00
-- url     : https://prove2.me/theorems/8752c69e-c372-5a18-b02e-1054b806087f
-- title:
--   T: line derivative preserves polynomial
-- statement:
--   The T construction uses the line derivative preserves polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativePreservesPolynomialStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativePreservesPolynomialStatement.lean#L6-L11

import Mathlib
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativePreservesPolynomial
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativePreservesPolynomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.line_derivative_preserves_polynomial : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, ∀ γ ∈ Lines σ G.V,
      derL om (fun t => γ (Multiplicative.ofAdd t)) Ψ ∈ GlobalTheory.ThK.PolData B G.M := by sorry
