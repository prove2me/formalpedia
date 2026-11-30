-- Prove2me | Theorems.hex_b8.hex_b8.Thm_GlobalTheory_T_isGramFrame_embeddingMatrixNormOfVector
-- name    : GlobalTheory.T.isGramFrame_embeddingMatrixNormOfVector
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:59.129134+00:00
-- url     : https://prove2.me/theorems/b8b8aa9b-b0fe-5752-85b4-9c8f37e84897
-- title:
--   T: is Gram Frame embedding Matrix Norm Of Vector
-- statement:
--   The T construction uses the is Gram Frame embedding Matrix Norm Of Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGramFrameEmbeddingMatrixNormOfVectorStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGramFrameEmbeddingMatrixNormOfVectorStatement.lean#L9-L10

import Mathlib
import Definitions.hex_49.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramFrameEmbeddingMatrixNormOfVector
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramFrameEmbeddingMatrixNormOfVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isGramFrame_embeddingMatrixNormOfVector : ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] (Y : (K →+* ℂ) → Matrix ι ι ℂ), (∀ σ, (Y σ).det ≠ 0) → IsGram (Pi.basisFun K ι) (fun v => (Y v.embedding)⁻¹) (matNorm Y) ∧ HasGram (matNorm Y) := by sorry
