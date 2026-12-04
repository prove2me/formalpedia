-- Prove2me | Theorems.hex_56.hex_f1.Thm_GlobalTheory_Chain_IoLift_CoverKernel_pairSum_apply
-- name    : GlobalTheory.Chain.IoLift.CoverKernel.pairSum_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:30:44.954178+00:00
-- url     : https://prove2.me/theorems/56f1ca87-3d45-5b6e-b5d0-e2c53a5eca9a
-- title:
--   Cover Kernel: pair Sum apply
-- statement:
--   The Cover Kernel construction uses the pair Sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoverKerOfDown.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoverKerOfDown.lean#L70-L73

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoverKerOfDown
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
open GlobalTheory.RealPar.DerivedAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift GlobalTheory.Chain.IoLift.CoverKernel
variable {p q r s : ℕ}

theorem GlobalTheory.Chain.IoLift.CoverKernel.pairSum_apply {U Y Z₁ Z₂ : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
    [NormedAddCommGroup Z₁] [InnerProductSpace ℂ Z₁] [NormedAddCommGroup Z₂] [InnerProductSpace ℂ Z₂]
    (B₁ : U →ₗ[ℂ] Y →ₛₗ[starRingEnd ℂ] Z₁) (B₂ : U →ₗ[ℂ] Y →ₛₗ[starRingEnd ℂ] Z₂) (P : U) (y : Y) :
    pairSum B₁ B₂ P y = WithLp.toLp 2 (B₁ P y, B₂ P y) := by sorry
