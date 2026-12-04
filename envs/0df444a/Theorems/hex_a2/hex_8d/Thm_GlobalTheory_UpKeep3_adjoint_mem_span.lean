-- Prove2me | Theorems.hex_a2.hex_8d.Thm_GlobalTheory_UpKeep3_adjoint_mem_span
-- name    : GlobalTheory.UpKeep3.adjoint_mem_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:46:44.24914+00:00
-- url     : https://prove2.me/theorems/a28dfdbd-2a0f-5dac-b81a-3cdcf96e49b3
-- title:
--   Up Keep3: adjoint mem span
-- statement:
--   The Up Keep3 construction uses the adjoint mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdjointCompositeLiftRowMemSpanGoodRationalForms.lean#L56-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdjointCompositeLiftRowMemSpanGoodRationalForms.lean#L56-L74

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_de.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryRep
import Definitions.hex_6a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapOpOfKForm
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_c9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdjointCompositeLiftRowMemSpanGoodRationalForms
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.UpKeep3.adjoint_mem_span {K G V E H ι : Type} [Field K] {σ : K →+* ℂ} [Group G] [Fintype G] [AddCommGroup V] [Module K V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (j : V →ₛₗ[σ] E) (b : ι → V) (hsp : Submodule.span ℂ (Set.range fun k => j (b k)) = ⊤) (r : Representation K G V)
    (π : Representation ℂ G H) (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (Θ : E →ₗ[ℂ] H)
    (hρ : ∃ ρ : Representation ℂ G E, (∀ g z, j (r g z) = ρ g (j z)) ∧ (∀ g y, ‖ρ g y‖ = ‖y‖) ∧ ∀ g y, Θ (ρ g y) = π g (Θ y))
    (a l : G → K) (u : H) (ha : ∑ g, σ (a g) • π g u = u) (hl : ∑ g, σ (l g) • π g u = u) :
    LinearMap.adjoint Θ u ∈ Submodule.span ℂ (Set.range fun z => j ((∑ g, a g • r g) ((∑ g, l g • r g) z))) := by sorry
