-- Prove2me | Theorems.hex_57.hex_bf.Thm_GlobalTheory_IntwLeftMul_colMap_val
-- name    : GlobalTheory.IntwLeftMul.colMap_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:42:06.853539+00:00
-- url     : https://prove2.me/theorems/57bfb295-52ac-5f48-8a36-e9b4e3ff2b11
-- title:
--   Intw Left Mul: col Map val
-- statement:
--   The Intw Left Mul construction uses the col Map val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerMatrixCoefficients.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerMatrixCoefficients.lean#L27-L29

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.IntwLeftMul

theorem GlobalTheory.IntwLeftMul.colMap_val {V : Type} [AddCommGroup V] [Module ℂ V] (D : Submodule ℂ V) {m : ℕ}
    (b : Fin m → V) (hbD : ∀ i, b i ∈ D) (j : Fin m) (v : EuclideanSpace ℂ (Fin (m * m))) :
    ((colMap D b hbD j v : D) : V) = ∑ i, v (finProdFinEquiv (i, j)) • b i := by sorry
