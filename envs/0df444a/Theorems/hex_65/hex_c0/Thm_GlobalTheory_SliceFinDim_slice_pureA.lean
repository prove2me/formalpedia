-- Prove2me | Theorems.hex_65.hex_c0.Thm_GlobalTheory_SliceFinDim_slice_pureA
-- name    : GlobalTheory.SliceFinDim.slice_pureA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:55:58.064997+00:00
-- url     : https://prove2.me/theorems/65c01589-9c05-514c-a950-10aa8dbbaa88
-- title:
--   Slice Fin Dim: slice pure A
-- statement:
--   The Slice Fin Dim construction uses the slice pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyFiniteDimSpan.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyFiniteDimSpan.lean#L97-L101

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpan
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SliceFinDim
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.SliceFinDim.slice_pureA (y : κ → Ainf F) (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ)
    (g : (κ → Af F) → ℂ) :
    slice F y (pureA F f g) = f (fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F (y i)) • g := by sorry
