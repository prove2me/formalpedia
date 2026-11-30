-- Prove2me | Theorems.hex_d1.hex_d7.Thm_GlobalTheory_CompanionTheory_Rodier_PiCoinv_pureSpan_le_twKer
-- name    : GlobalTheory.CompanionTheory.Rodier.PiCoinv.pureSpan_le_twKer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:36:10.108702+00:00
-- url     : https://prove2.me/theorems/d1d769c7-4afd-5ff3-8891-fd6b1fe04868
-- title:
--   Pi Coinv: pure Span le tw Ker
-- statement:
--   The Pi Coinv construction uses the pure Span le tw Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetTensorProductEquiv.lean#L159-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetTensorProductEquiv.lean#L159-L218

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_e1.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetTensorProductEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.PiCoinv
variable {α : Type} [Fintype α] {Γ X : α → Type} [∀ a, Group (Γ a)] [∀ a, AddCommGroup (X a)]
  [∀ a, Module ℂ (X a)]

theorem GlobalTheory.CompanionTheory.Rodier.PiCoinv.pureSpan_le_twKer (π : ∀ a, Representation ℂ (Γ a) (X a)) (H : ∀ a, Subgroup (Γ a))
    (χ : ∀ a, H a →* ℂˣ) :
    (pureSpan fun a => twKer (π a) (H a) (χ a)) ≤ twKer (piTensor π) (piSub H) (piChar χ) := by sorry
