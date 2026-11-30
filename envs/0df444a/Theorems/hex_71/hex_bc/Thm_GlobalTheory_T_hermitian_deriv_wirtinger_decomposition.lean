-- Prove2me | Theorems.hex_71.hex_bc.Thm_GlobalTheory_T_hermitian_deriv_wirtinger_decomposition
-- name    : GlobalTheory.T.hermitian_deriv_wirtinger_decomposition
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:11:06.20968+00:00
-- url     : https://prove2.me/theorems/71bc8acb-20bb-56f4-a480-3007d21665c2
-- title:
--   T: hermitian deriv wirtinger decomposition
-- statement:
--   The T construction uses the hermitian deriv wirtinger decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDerivWirtingerDecompositionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDerivWirtingerDecompositionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecomposition
import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_56.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecompositionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_deriv_wirtinger_decomposition : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (H : E → Matrix (Fin m) (Fin m) ℂ) (w : E), (∀ᶠ w' in 𝓝 w, (H w').IsHermitian) → (∀ a b, DifferentiableAt ℝ (fun w' => H w' a b) w) → ∀ ξ : E, dMat H w ξ = wirt H w ξ + (wirt H w ξ)ᴴ := by sorry
