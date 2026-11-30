-- Prove2me | Theorems.hex_ce.hex_ae.Thm_GlobalTheory_CuspCompare_perp_cond
-- name    : GlobalTheory.CuspCompare.perp_cond
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:37:43.925151+00:00
-- url     : https://prove2.me/theorems/ceae17fe-d367-5d3d-8b28-01992d521b55
-- title:
--   Cusp Compare: perp cond
-- statement:
--   The Cusp Compare construction uses the perp cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L248-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L248-L269

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
variable {E A : Type} [CommRing E] [CommRing A] (ι : E →+* A) {n r : ℕ}
  {C R : Matrix (Fin n) (Fin r) E} {B L : Matrix (Fin r) (Fin n) E}

theorem GlobalTheory.CuspCompare.perp_cond (hL : L * C = 1) (hR : B * R = 1) (m : Matrix (Fin n) (Fin n) A) :
    ((∀ y, B.map ι *ᵥ y = 0 → ∃ a, m *ᵥ y = C.map ι *ᵥ a) ↔ (1 - C * L).map ι * m * (1 - R * B).map ι = 0) ∧
    ((∀ x : Fin n → E, B *ᵥ x = 0 → ∃ a, m *ᵥ (fun i => ι (x i)) = C.map ι *ᵥ a) ↔
      (1 - C * L).map ι * m * (1 - R * B).map ι = 0) := by sorry
