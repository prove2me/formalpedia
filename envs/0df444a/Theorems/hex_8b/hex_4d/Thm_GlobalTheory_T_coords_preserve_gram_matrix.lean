-- Prove2me | Theorems.hex_8b.hex_4d.Thm_GlobalTheory_T_coords_preserve_gram_matrix
-- name    : GlobalTheory.T.coords_preserve_gram_matrix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:02.37368+00:00
-- url     : https://prove2.me/theorems/8b4d5585-af95-51c1-a010-3a3200228a4e
-- title:
--   T: coords preserve gram matrix
-- statement:
--   The T construction uses the coords preserve gram matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordsPreserveGramMatrixStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordsPreserveGramMatrixStatement.lean#L9-L12

import Mathlib
import Definitions.hex_61.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrix
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrixStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coords_preserve_gram_matrix : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ g : UA σ W.J, (crd H g)ᵀ * (gI W₁.J).map (inclR (F := F) (AF F)) * (crd H g).map (cA σ) =
      (gI W₁.J).map (inclR (F := F) (AF F)) := by sorry
