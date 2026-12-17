-- Prove2me | Theorems.hex_d7.hex_f1.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__prod_80645690f0e5
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__prod_80645690f0e5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:10:12.037462+00:00
-- url     : https://prove2.me/theorems/d7f160fb-41b5-5ac8-9e47-77a55ae83109
-- title:
--   P2 M Global Theory Companion Theory EGlue Tensor One ap  prod 80645690f0e5: P2 M Global Theory Companion Theory EGlue Tensor One ap  prod 80645690f0e5
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Tensor One ap  prod 80645690f0e5 construction uses the P2 M Global Theory Companion Theory EGlue Tensor One ap  prod 80645690f0e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L67-L76

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_4d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFirstStep
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.TensorOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__prod_80645690f0e5 (T : Sm E a →ₗ[ℂ] Sm E a) (φ₁ : Sm E a) (φ₂ : Sm E b) :
    ap₁ T (fun x : H E a b => φ₁.1 x.1 * φ₂.1 x.2) = fun x => (T φ₁).1 x.1 * φ₂.1 x.2 := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«TensorOne».«ap₁_prod» := P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__prod_80645690f0e5
