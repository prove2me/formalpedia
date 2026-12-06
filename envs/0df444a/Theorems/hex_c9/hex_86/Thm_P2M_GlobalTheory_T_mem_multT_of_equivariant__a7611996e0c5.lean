-- Prove2me | Theorems.hex_c9.hex_86.Thm_P2M_GlobalTheory_T_mem_multT_of_equivariant__a7611996e0c5
-- name    : P2M_GlobalTheory_T_mem_multT_of_equivariant__a7611996e0c5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:50:51.074387+00:00
-- url     : https://prove2.me/theorems/c98662da-fa84-5e8e-b419-9238b7a311af
-- title:
--   P2 M Global Theory T mem mult T of equivariant  a7611996e0c5: P2 M Global Theory T mem mult T of equivariant  a7611996e0c5
-- statement:
--   The P2 M Global Theory T mem mult T of equivariant  a7611996e0c5 construction uses the P2 M Global Theory T mem mult T of equivariant  a7611996e0c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMultTOfEquivariantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMultTOfEquivariantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_23.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMultTOfEquivariant
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_65.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMultTOfEquivariantStatement
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory GlobalTheory.DefLift GlobalTheory.Chain
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_mem_multT_of_equivariant__a7611996e0c5 : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (π : D.what₂.Tau → Matrix.unitaryGroup (Fin V.rank) ℂ → Module.End ℂ (SmT M)) (J : Set (GA D V)) (χ : GA D V → ℂ) (L : SmT M →ₗ[ℂ] (GA D V → ℂ)), IsInfFam θ → V.SigOK → AllPlus M → (∀ τ, FiniteDimensional ℂ (M.H τ) ∧ M.sm τ = ⊤) → FiniteDimensional ℂ (SmT M) → Function.Injective (inclT M) → IsTensAct M π → (∀ x, IsAutFun V (L x)) → (∀ x, ∀ k ∈ J, ∀ g, L x (g * k) = χ k * L x g) → (∀ τ u x, L (π τ u x) = rTr V (atTau θ V τ (unfr M τ u)) (L x)) → L ∈ MultT θ M J χ := by sorry

alias «GlobalTheory».«T».«mem_multT_of_equivariant'» := P2M_GlobalTheory_T_mem_multT_of_equivariant__a7611996e0c5
