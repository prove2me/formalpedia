-- Prove2me | Theorems.hex_76.hex_0e.Thm_GlobalTheory_LocMod_BoxModel_isLocallyConstant_of_near
-- name    : GlobalTheory.LocMod.BoxModel.isLocallyConstant_of_near
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:20:55.269677+00:00
-- url     : https://prove2.me/theorems/760e78bf-bf23-5053-9b3f-3270e4f78a59
-- title:
--   Box Model: is Locally Constant of near
-- statement:
--   The Box Model construction uses the is Locally Constant of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L120-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L120-L131

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_0c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanSchwartzBruhatProductEqTop
import Definitions.hex_52.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalModelBoxProductOrthogonalSumTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.BoxModel
open GlobalTheory.LocFlat.CFac
variable {D : D7}

theorem GlobalTheory.LocMod.BoxModel.isLocallyConstant_of_near {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    (χ : G → ℂ) (hχ : ∀ a b, χ (a + b) = χ a * χ b) (t₀ : G) (h0 : χ t₀ ≠ 0) (U : Set G) (hU : U ∈ nhds t₀)
    (hc : ∀ t ∈ U, χ t = χ t₀) : IsLocallyConstant χ := by sorry
