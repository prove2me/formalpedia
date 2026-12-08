-- Prove2me | Theorems.hex_74.hex_bd.Thm_GlobalTheory_LocMod_PinModel_exists_dbl_closed
-- name    : GlobalTheory.LocMod.PinModel.exists_dbl_closed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T22:27:49.792492+00:00
-- url     : https://prove2.me/theorems/74bd7f0c-87a2-53c3-9b1f-500e7b0583cb
-- title:
--   Pin Model: exists dbl closed
-- statement:
--   The Pin Model construction uses the exists dbl closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsDblClosed.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsDblClosed.lean#L33-L48

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_77.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDblClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.PinModel
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocMod.PinModel.exists_dbl_closed (D : D7) : ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
    (_ : IsNonarchimedeanLocalField k) (p : Place D k) (ψ : AddChar (AF D.host.F) ℂ) (B : BesLev D 1) (J : JacLev D 1) (B' : BesLev D 0),
    Nonempty (StepBF ψ B J) ∧ Nonempty (StepFB (σ := 0) ψ J B') ∧ Nonempty (Link B B'.L B'.ζ) ∧
      Nonempty (Dbl (σ := 0) p B J B' Unit Unit Unit 0) := by sorry
