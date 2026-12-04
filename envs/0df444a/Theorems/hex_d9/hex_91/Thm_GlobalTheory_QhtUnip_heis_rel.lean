-- Prove2me | Theorems.hex_d9.hex_91.Thm_GlobalTheory_QhtUnip_heis_rel
-- name    : GlobalTheory.QhtUnip.heis_rel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:59:03.917573+00:00
-- url     : https://prove2.me/theorems/d99180ac-b4ac-537e-ba49-6b5852f3ad28
-- title:
--   Qht Unip: heis rel
-- statement:
--   The Qht Unip construction uses the heis rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCoordsFormula.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCoordsFormula.lean#L41-L49

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrixStatement
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCoordsFormula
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
open GlobalTheory GlobalTheory.QhtUnip

theorem GlobalTheory.QhtUnip.heis_rel : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ (g : UA σ W.J) (a w : Fin m → AE F E) (α : AE F E), crd H g = Heisenberg₂ a w α →
      (∀ k, a k = -∑ j, inclR (F := F) (AF F) (W₁.J k j) * cA σ (w j)) ∧
      cA σ (2 * α + ∑ j, ∑ k, w j * inclR (F := F) (AF F) (W₁.J j k) * cA σ (w k)) =
        2 * α + ∑ j, ∑ k, w j * inclR (F := F) (AF F) (W₁.J j k) * cA σ (w k) := by sorry
