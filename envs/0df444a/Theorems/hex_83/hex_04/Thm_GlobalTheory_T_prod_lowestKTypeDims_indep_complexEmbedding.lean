-- Prove2me | Theorems.hex_83.hex_04.Thm_GlobalTheory_T_prod_lowestKTypeDims_indep_complexEmbedding
-- name    : GlobalTheory.T.prod_lowestKTypeDims_indep_complexEmbedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:41:53.694665+00:00
-- url     : https://prove2.me/theorems/8304f0af-3b8d-5fef-885f-b58fbaab3314
-- title:
--   T: prod lowest KType Dims indep complex Embedding
-- statement:
--   The T construction uses the prod lowest KType Dims indep complex Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdLowestKTypeDimsIndepComplexEmbeddingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdLowestKTypeDimsIndepComplexEmbeddingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdLowestKTypeDimsIndepComplexEmbedding
import Mathlib
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdLowestKTypeDimsIndepComplexEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_lowestKTypeDims_indep_complexEmbedding : ∀ (D : D7) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (∏ ρ, ((dimK _ _ (kapAt (Wc D i) σ ρ) : ℚ) : ℂ)) = ((∏ τ, GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.dimAt D i τ : ℝ) : ℂ) := by sorry
