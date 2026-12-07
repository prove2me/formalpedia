-- Prove2me | Theorems.hex_83.hex_6f.Thm_GlobalTheory_ArchWeilCont_bounded_of_weakly_bounded
-- name    : GlobalTheory.ArchWeilCont.bounded_of_weakly_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:39.540919+00:00
-- url     : https://prove2.me/theorems/836f8da3-902c-5648-8b40-1143e3384fdd
-- title:
--   Arch Weil Cont: bounded of weakly bounded
-- statement:
--   The Arch Weil Cont construction uses the bounded of weakly bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartProduct.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartProduct.lean#L15-L20

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchWeilCont

theorem GlobalTheory.ArchWeilCont.bounded_of_weakly_bounded {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type} (x : ι → V)
    (h : ∀ T : V →L[ℂ] ℂ, ∃ C, ∀ i, ‖T (x i)‖ ≤ C) : ∃ C, ∀ i, ‖x i‖ ≤ C := by sorry
