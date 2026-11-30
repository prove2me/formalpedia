-- Prove2me | Theorems.hex_92.hex_02.Thm_GlobalTheory_CuspCompare_inUnipRad_iff
-- name    : GlobalTheory.CuspCompare.inUnipRad_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:38:30.819125+00:00
-- url     : https://prove2.me/theorems/9202f275-8998-5f39-a3d7-6b89f506921c
-- title:
--   Cusp Compare: in Unip Rad iff
-- statement:
--   The Cusp Compare construction uses the in Unip Rad iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L339-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L339-L355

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
open Formalism.MainNotions.S Formalism.UG NumberField
open scoped TensorProduct

theorem GlobalTheory.CuspCompare.inUnipRad_iff (I : AutInst) {A : Type} [CommRing A] (ι : I.E →+* A) (s : A →+* A)
    (hs : ∀ x, s (ι x) = ι (star x)) {r : ℕ} {C R : Matrix (Fin I.n) (Fin r) I.E} {L : Matrix (Fin r) (Fin I.n) I.E}
    (hL : L * C = 1) (hR : cT (starRingEnd I.E) C * I.J * R = 1) (g : Matrix (Fin I.n) (Fin I.n) A) :
    I.InUnipRad s (I.J.map ι) (Submodule.span A ((fun w : Fin I.n → I.E => fun i => ι (w i)) ''
      (Submodule.span I.E (Set.range C.col) : Set _))) g ↔
      UnipEq ι C R (cT (starRingEnd I.E) C * I.J) L (g - 1) := by sorry
