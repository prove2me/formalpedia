-- Prove2me | Theorems.hex_4e.hex_51.Thm_GlobalTheory_QhtUnip_heis_rel_of_unit
-- name    : GlobalTheory.QhtUnip.heis_rel_of_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:59:27.267735+00:00
-- url     : https://prove2.me/theorems/4e517b95-0129-5c4b-9faf-ade50d6ac448
-- title:
--   Qht Unip: heis rel of unit
-- statement:
--   The Qht Unip construction uses the heis rel of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCoordsFormula.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCoordsFormula.lean#L18-L39

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrixStatement
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCoordsFormula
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
open GlobalTheory GlobalTheory.QhtUnip

theorem GlobalTheory.QhtUnip.heis_rel_of_unit {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ e, σ (σ e) = e) {m : ℕ} (J₁ : Matrix (Fin m) (Fin m) E) (a w : Fin m → AE F E) (α : AE F E)
    (hU : (Heisenberg₂ a w α)ᵀ * (gI J₁).map (inclR (F := F) (AF F)) * (Heisenberg₂ a w α).map (cA σ) =
      (gI J₁).map (inclR (F := F) (AF F))) :
    (∀ k, a k = -∑ j, inclR (F := F) (AF F) (J₁ k j) * cA σ (w j)) ∧
      cA σ (2 * α + ∑ j, ∑ k, w j * inclR (F := F) (AF F) (J₁ j k) * cA σ (w k)) =
        2 * α + ∑ j, ∑ k, w j * inclR (F := F) (AF F) (J₁ j k) * cA σ (w k) := by sorry
