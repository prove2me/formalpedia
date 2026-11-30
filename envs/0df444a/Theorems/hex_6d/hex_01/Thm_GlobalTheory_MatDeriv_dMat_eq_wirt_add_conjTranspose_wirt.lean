-- Prove2me | Theorems.hex_6d.hex_01.Thm_GlobalTheory_MatDeriv_dMat_eq_wirt_add_conjTranspose_wirt
-- name    : GlobalTheory.MatDeriv.dMat_eq_wirt_add_conjTranspose_wirt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:33.263148+00:00
-- url     : https://prove2.me/theorems/6d017556-4329-512d-8758-3fab8360d98b
-- title:
--   Mat Deriv: d Mat eq wirt add conj Transpose wirt
-- statement:
--   The Mat Deriv construction uses the d Mat eq wirt add conj Transpose wirt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDerivWirtingerDecomposition.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDerivWirtingerDecomposition.lean#L21-L30

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_5c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecomposition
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
open GlobalTheory GlobalTheory.MatDeriv

theorem GlobalTheory.MatDeriv.dMat_eq_wirt_add_conjTranspose_wirt : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (H : E → Matrix (Fin m) (Fin m) ℂ) (w : E), (∀ᶠ w' in 𝓝 w, (H w').IsHermitian) → (∀ a b, DifferentiableAt ℝ (fun w' => H w' a b) w) → ∀ ξ : E, dMat H w ξ = wirt H w ξ + (wirt H w ξ)ᴴ := by sorry
