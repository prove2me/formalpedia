-- Prove2me | Theorems.hex_9a.hex_94.Thm_GlobalTheory_UpKeep3_untwist_adjoint
-- name    : GlobalTheory.UpKeep3.untwist_adjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:46:14.560796+00:00
-- url     : https://prove2.me/theorems/9a94c56f-5ec4-50b7-8a44-d9f07296a2d1
-- title:
--   Up Keep3: untwist adjoint
-- statement:
--   The Up Keep3 construction uses the untwist adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdjointCompositeLiftRowMemSpanGoodRationalForms.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdjointCompositeLiftRowMemSpanGoodRationalForms.lean#L76-L84

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_de.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryRep
import Definitions.hex_6a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapOpOfKForm
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_c9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdjointCompositeLiftRowMemSpanGoodRationalForms
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.UpKeep3

theorem GlobalTheory.UpKeep3.untwist_adjoint {s : Bool} {E H ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (Θ : E →ₗ[ℂ] H) (u : H) (f : ι → E) (f' : κ → E)
    (hf : ∀ i, ∃ k, f i = f' k)
    (h : LinearMap.adjoint (Tw.map s Θ) (Tw.mk s u) ∈ Submodule.span ℂ (Set.range fun i => Tw.mk s (f i))) :
    LinearMap.adjoint Θ u ∈ Submodule.span ℂ (Set.range f') := by sorry
