-- Prove2me | Theorems.hex_a7.hex_94.Thm_GlobalTheory_CompanionTheory_BZNuPair_WhitSub_exists_irr_sub
-- name    : GlobalTheory.CompanionTheory.BZNuPair.WhitSub.exists_irr_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:35:43.875504+00:00
-- url     : https://prove2.me/theorems/a794ebd9-d6e6-5423-a0d4-92caaa61c640
-- title:
--   Whit Sub: exists irr sub
-- statement:
--   The Whit Sub construction uses the exists irr sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTwoBlockInjectiveIrreducible.lean#L45-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTwoBlockInjectiveIrreducible.lean#L45-L100

import Mathlib
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono
import Definitions.hex_e3.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientEquivOfIrreducibleImageStatement
import Definitions.hex_a2.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientOfExtensionStatement
import Definitions.hex_86.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSubquotientEquivStatement
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLevi
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_fb.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockInjectiveIrreducible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.BZNuPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.WhitSub

theorem GlobalTheory.CompanionTheory.BZNuPair.WhitSub.exists_irr_sub : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ∀ (d : Fin 2 → ℕ) (X : Type) [AddCommGroup X] [Module ℂ X]
    (J : Representation ℂ (Levi k fun a => Fin (d a)) X), IsSmooth J → HasFiniteLength J → Nontrivial (X ⧸ whitKer ψ d J) →
    ∃ (S : IrrRep (GL (Fin (d 0)) k)) (f : S.ρ.IntertwiningMap (whit2 ψ d J)), Function.Injective f := by sorry
