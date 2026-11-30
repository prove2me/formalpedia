-- Prove2me | Theorems.hex_db.hex_07.Thm_GlobalTheory_CuspCompare_hform_mulVec
-- name    : GlobalTheory.CuspCompare.hform_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:39:07.26383+00:00
-- url     : https://prove2.me/theorems/db072ca3-4abd-53f8-8be8-0a643d659486
-- title:
--   Cusp Compare: hform mul Vec
-- statement:
--   The Cusp Compare construction uses the hform mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L308-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L308-L313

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
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_81.hex_01.Thm_GlobalTheory_Member_RatElt_hform_mulVec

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
open Formalism.UG

theorem GlobalTheory.CuspCompare.hform_mulVec (s : A →+* A) (J : Matrix (Fin n) (Fin n) A) (C : Matrix (Fin n) (Fin r) A) (a : Fin r → A)
    (y : Fin n → A) : hform s J (C *ᵥ a) y = (s ∘ a) ⬝ᵥ ((cT s C * J) *ᵥ y) := by sorry
