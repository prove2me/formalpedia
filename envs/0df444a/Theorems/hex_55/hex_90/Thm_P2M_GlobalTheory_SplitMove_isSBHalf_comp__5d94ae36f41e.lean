-- Prove2me | Theorems.hex_55.hex_90.Thm_P2M_GlobalTheory_SplitMove_isSBHalf_comp__5d94ae36f41e
-- name    : P2M_GlobalTheory_SplitMove_isSBHalf_comp__5d94ae36f41e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:20:46.99406+00:00
-- url     : https://prove2.me/theorems/5590bc48-77f8-5069-85d3-bb7e5856af3b
-- title:
--   P2 M Global Theory Split Move is SBHalf comp  5d94ae36f41e: P2 M Global Theory Split Move is SBHalf comp  5d94ae36f41e
-- statement:
--   The P2 M Global Theory Split Move is SBHalf comp  5d94ae36f41e construction uses the P2 M Global Theory Split Move is SBHalf comp  5d94ae36f41e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntSubIsLattice.lean#L228-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntSubIsLattice.lean#L228-L237

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_93.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntSubIsLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitMove
variable {D : D7}
variable {S T : HSp D}

theorem P2M_GlobalTheory_SplitMove_isSBHalf_comp__5d94ae36f41e {e : AE D} {Λ Λ' : AddSubgroup (WO S T)} {g : GA D S} {h : GA D T}
    (hΛ : ∀ u, u ∈ Λ ↔ actO S T g h u ∈ Λ') {Ψ : WO S T → ℂ} (hΨ : IsSBHalf e Λ' Ψ) :
    IsSBHalf e Λ fun t => Ψ (actO S T g h t) := by sorry

alias «GlobalTheory».«SplitMove».«isSBHalf_comp₂» := P2M_GlobalTheory_SplitMove_isSBHalf_comp__5d94ae36f41e
