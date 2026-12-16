-- Prove2me | Theorems.hex_bc.hex_71.Thm_GlobalTheory_IndexIdeal_extChar_toCompl
-- name    : GlobalTheory.IndexIdeal.extChar_toCompl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:51:27.214545+00:00
-- url     : https://prove2.me/theorems/bc714913-d79e-59f7-a40b-ca4bb85319e5
-- title:
--   Index Ideal: ext Char to Compl
-- statement:
--   The Index Ideal construction uses the ext Char to Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L217-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L217-L218

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.IndexIdeal
variable (ℓ : ℕ) [Fact ℓ.Prime] (Λ : Type) [CommRing Λ]
variable {Λ}

theorem GlobalTheory.IndexIdeal.extChar_toCompl {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] (χ : Λ →+* O) (a : Λ) :
    extChar ℓ χ (toCompl ℓ Λ a) = χ a := by sorry
