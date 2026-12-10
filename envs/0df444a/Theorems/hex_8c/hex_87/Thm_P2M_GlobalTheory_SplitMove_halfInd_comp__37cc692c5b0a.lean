-- Prove2me | Theorems.hex_8c.hex_87.Thm_P2M_GlobalTheory_SplitMove_halfInd_comp__37cc692c5b0a
-- name    : P2M_GlobalTheory_SplitMove_halfInd_comp__37cc692c5b0a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:14:31.310012+00:00
-- url     : https://prove2.me/theorems/8c873572-3e1a-5cf6-a62c-5fbb5b077526
-- title:
--   P2 M Global Theory Split Move half Ind comp  37cc692c5b0a: P2 M Global Theory Split Move half Ind comp  37cc692c5b0a
-- statement:
--   The P2 M Global Theory Split Move half Ind comp  37cc692c5b0a construction uses the P2 M Global Theory Split Move half Ind comp  37cc692c5b0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntSubIsLattice.lean#L239-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntSubIsLattice.lean#L239-L244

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

theorem P2M_GlobalTheory_SplitMove_halfInd_comp__37cc692c5b0a {e : AE D} {Λ Λ' : AddSubgroup (WO S T)} {g : GA D S} {h : GA D T}
    (hΛ : ∀ u, u ∈ Λ ↔ actO S T g h u ∈ Λ') (t : WO S T) : halfInd e Λ' (actO S T g h t) = halfInd e Λ t := by sorry

alias «GlobalTheory».«SplitMove».«halfInd_comp₂» := P2M_GlobalTheory_SplitMove_halfInd_comp__37cc692c5b0a
