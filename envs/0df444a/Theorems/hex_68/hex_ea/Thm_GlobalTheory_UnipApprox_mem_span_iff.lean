-- Prove2me | Theorems.hex_68.hex_ea.Thm_GlobalTheory_UnipApprox_mem_span_iff
-- name    : GlobalTheory.UnipApprox.mem_span_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:40:30.077173+00:00
-- url     : https://prove2.me/theorems/68ea657b-69e5-59ec-8b16-f4f486dae83c
-- title:
--   Unip Approx: mem span iff
-- statement:
--   The Unip Approx construction uses the mem span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L306-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L306-L325

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.UnipApprox.mem_span_iff {B : Type} [CommRing B] (ι : A →+* B) {e : Matrix n n A} (he : e * e = e)
    (W : Submodule A (n → A)) (hW : ∀ x, x ∈ W ↔ e *ᵥ x = x) (x : n → B) :
    x ∈ Submodule.span B ((fun w : n → A => fun i => ι (w i)) '' (W : Set _)) ↔ e.map ι *ᵥ x = x := by sorry
