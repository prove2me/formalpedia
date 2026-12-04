-- Prove2me | Theorems.hex_d7.hex_a4.Thm_GlobalTheory_T_highestWeightAt_conjugate_embedding_rev_neg
-- name    : GlobalTheory.T.highestWeightAt_conjugate_embedding_rev_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:54:27.142254+00:00
-- url     : https://prove2.me/theorems/d7a43aa9-a225-5cda-b9df-aa0214b98478
-- title:
--   T: highest Weight At conjugate embedding rev neg
-- statement:
--   The T construction uses the highest Weight At conjugate embedding rev neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HighestWeightAtConjugateEmbeddingRevNegStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HighestWeightAtConjugateEmbeddingRevNegStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighestWeightAtConjugateEmbeddingRevNeg
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighestWeightAtConjugateEmbeddingRevNegStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.highestWeightAt_conjugate_embedding_rev_neg : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : Formalism.L2.NG.AlgWt L n) (τ : L →+* ℂ) (lam' : Fin n → ℤ), a.HWAt (ComplexEmbedding.conjugate τ) lam' → a.HWAt τ (fun i => -lam' (Fin.rev i)) := by sorry
