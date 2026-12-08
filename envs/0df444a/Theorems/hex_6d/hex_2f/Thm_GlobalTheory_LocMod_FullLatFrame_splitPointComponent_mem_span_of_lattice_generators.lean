-- Prove2me | Theorems.hex_6d.hex_2f.Thm_GlobalTheory_LocMod_FullLatFrame_splitPointComponent_mem_span_of_lattice_generators
-- name    : GlobalTheory.LocMod.FullLatFrame.splitPointComponent_mem_span_of_lattice_generators
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:25:21.604819+00:00
-- url     : https://prove2.me/theorems/6d2fd388-4c47-5b5e-9833-37e83be7555d
-- title:
--   Full Lat Frame: split Point Component mem span of lattice generators
-- statement:
--   The Full Lat Frame construction uses the split Point Component mem span of lattice generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPointComponentMemSpanOfLatticeGenerators.lean#L38-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPointComponentMemSpanOfLatticeGenerators.lean#L38-L55

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_70.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeIndicatorOnSplitHalfEqHalfIndicator
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointComponentMemSpanOfLatticeGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.FullLatFrame
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (q : GlobalTheory.FinPl.SplitPt D k)
variable {S : HSp D}

theorem GlobalTheory.LocMod.FullLatFrame.splitPointComponent_mem_span_of_lattice_generators {L : GlobalTheory.FinPl.Lat S} (G : Finset (Fin S.rank → D.host.E))
    (hG : Submodule.span (𝓞 D.host.E) (G : Set (Fin S.rank → D.host.E)) = L) {x : Fin S.rank → D.host.E} (hx : x ∈ L) :
    aux₃ q x ∈ Submodule.span 𝒪[k] (aux₃ q '' (G : Set (Fin S.rank → D.host.E))) := by sorry
