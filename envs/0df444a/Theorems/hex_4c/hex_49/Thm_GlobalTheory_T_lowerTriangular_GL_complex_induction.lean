-- Prove2me | Theorems.hex_4c.hex_49.Thm_GlobalTheory_T_lowerTriangular_GL_complex_induction
-- name    : GlobalTheory.T.lowerTriangular_GL_complex_induction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:07:30.611811+00:00
-- url     : https://prove2.me/theorems/4c49741f-820f-56da-94e8-8ca0e14ab314
-- title:
--   T: lower Triangular GL complex induction
-- statement:
--   The T construction uses the lower Triangular GL complex induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTriangularGLComplexInductionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTriangularGLComplexInductionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_07.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTriangularGLComplexInduction
import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_06.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTriangularGLComplexInductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lowerTriangular_GL_complex_induction : ∀ {n : ℕ} (P : GL (Fin n) ℂ → Prop), P 1 → (∀ A B, P A → P B → P (A * B)) → (∀ D : GL (Fin n) ℂ, D.val.IsDiag → P D) → (∀ (i j : Fin n) (s : ℂ) (T : GL (Fin n) ℂ), j < i → T.val = transvection i j s → P T) → ∀ L : GL (Fin n) ℂ, L.val.BlockTriangular OrderDual.toDual → P L := by sorry
