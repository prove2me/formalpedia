-- Prove2me | Theorems.hex_79.hex_e7.Thm_GlobalTheory_SliceFinDim_slices_finDim
-- name    : GlobalTheory.SliceFinDim.slices_finDim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:59:21.144426+00:00
-- url     : https://prove2.me/theorems/79e711b8-0113-529d-bd15-ba9f608855a8
-- title:
--   Slice Fin Dim: slices fin Dim
-- statement:
--   The Slice Fin Dim construction uses the slices fin Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyFiniteDimSpan.lean#L103-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyFiniteDimSpan.lean#L103-L119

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

theorem GlobalTheory.SliceFinDim.slices_finDim (Φ : (κ → AF F) → ℂ) (hΦ : Φ ∈ schA F κ) :
    ∃ W : Submodule ℂ ((κ → Af F) → ℂ), FiniteDimensional ℂ W ∧ ∀ y, slice F y Φ ∈ W := by sorry
