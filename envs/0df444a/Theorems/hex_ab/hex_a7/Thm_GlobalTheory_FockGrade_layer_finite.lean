-- Prove2me | Theorems.hex_ab.hex_a7.Thm_GlobalTheory_FockGrade_layer_finite
-- name    : GlobalTheory.FockGrade.layer_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:35:38.082622+00:00
-- url     : https://prove2.me/theorems/aba7f6fc-2ba8-44ba-b445-f4de55ce1b92
-- title:
--   Fock Grade: layer finite
-- statement:
--   The Fock Grade construction uses the layer finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LowestWeightGeneratedFiltration.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LowestWeightGeneratedFiltration.lean#L46-L50

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowestWeightGeneratedFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FockGrade
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.FockGrade.layer_finite {act : Mat p q →ₗ[ℂ] Module.End ℂ V} {W : Submodule ℂ V} (hW : FiniteDimensional ℂ W)
    (m : ℕ) : FiniteDimensional ℂ (layer act W m) := by sorry
