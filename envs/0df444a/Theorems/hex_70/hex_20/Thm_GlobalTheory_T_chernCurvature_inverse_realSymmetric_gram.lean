-- Prove2me | Theorems.hex_70.hex_20.Thm_GlobalTheory_T_chernCurvature_inverse_realSymmetric_gram
-- name    : GlobalTheory.T.chernCurvature_inverse_realSymmetric_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:20:04.336484+00:00
-- url     : https://prove2.me/theorems/70201c46-9721-51fb-98ec-7c89d143948b
-- title:
--   T: chern Curvature inverse real Symmetric gram
-- statement:
--   The T construction uses the chern Curvature inverse real Symmetric gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernCurvatureInverseRealSymmetricGramStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernCurvatureInverseRealSymmetricGramStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureInverseRealSymmetricGram
import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_0f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureInverseRealSymmetricGramStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chernCurvature_inverse_realSymmetric_gram : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {g : ℕ} (H : E → Matrix (Fin g) (Fin g) ℂ) (z : E), GlobalTheory.HermFrame.MContDiffAt 2 H z → IsUnit (H z).det → (∀ᶠ x in 𝓝 z, (H x).IsSymm) → (∀ᶠ x in 𝓝 z, (H x).IsHermitian) → (∀ ξ η, GlobalTheory.HermFrame.mddbar H z ξ η = 0) → ∀ ξ η, GlobalTheory.HermFrame.curv (fun x => (H x)⁻¹) z ξ η = -((GlobalTheory.HermFrame.conn H z η)ᵀᴴ * GlobalTheory.HermFrame.conn H z ξ)ᵀ := by sorry
