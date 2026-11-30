-- Prove2me | Theorems.hex_6a.hex_eb.Thm_GlobalTheory_CuspCompare_UnipEq_of_map
-- name    : GlobalTheory.CuspCompare.UnipEq.of_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:37:38.007364+00:00
-- url     : https://prove2.me/theorems/6aeb862f-ff7d-509a-adf8-e5197d5e32e4
-- title:
--   Unip Eq: of map
-- statement:
--   The Unip Eq construction uses the of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L278-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L278-L289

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

theorem GlobalTheory.CuspCompare.UnipEq.of_map {J A' A'' : Type} [CommRing A'] [CommRing A''] {ι' : J → E →+* A'} {ι'' : E →+* A''}
    (ψ : J → A →+* A') (χ : A →+* A'') (hψ : ∀ j x, ψ j (ι x) = ι' j x) (hχ : ∀ x, χ (ι x) = ι'' x)
    (hinj : ∀ z, (∀ j, ψ j z = 0) → χ z = 0 → z = 0)
    {m : Matrix (Fin n) (Fin n) A} (h : ∀ j, UnipEq (ι' j) C R B L (m.map (ψ j)))
    (h' : UnipEq ι'' C R B L (m.map χ)) : UnipEq ι C R B L m := by sorry
