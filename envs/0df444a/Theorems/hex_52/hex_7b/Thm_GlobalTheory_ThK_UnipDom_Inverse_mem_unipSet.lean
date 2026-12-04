-- Prove2me | Theorems.hex_52.hex_7b.Thm_GlobalTheory_ThK_UnipDom_Inverse_mem_unipSet
-- name    : GlobalTheory.ThK.UnipDom.Inverse.mem_unipSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:48.694102+00:00
-- url     : https://prove2.me/theorems/527b9dde-256f-5639-be8d-59c182e57b11
-- title:
--   Inverse: mem unip Set
-- statement:
--   The Inverse construction uses the mem unip Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinatesInverse.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinatesInverse.lean#L100-L102

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.UnipDom.Inverse.mem_unipSet {σ : E →ₐ[F] E} {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁} {u : UA σ W.J}
    (hu : u ∈ unip σ W H') : u ∈ unipSet σ W.J H' := by sorry
