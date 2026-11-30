-- Prove2me | Theorems.hex_96.hex_83.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_Swap_coinv_of_intertwine
-- name    : GlobalTheory.CompanionTheory.ThetaGLLen.Swap.coinv_of_intertwine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:25:10.565059+00:00
-- url     : https://prove2.me/theorems/9683e837-c508-59ec-91b2-402f694935c5
-- title:
--   Swap: coinv of intertwine
-- statement:
--   The Swap construction uses the coinv of intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthCoinvariantsSwap.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthCoinvariantsSwap.lean#L15-L43

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_49.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaGLLen GlobalTheory.CompanionTheory.ThetaGLLen.Swap
variable {Γ G V V' : Type} [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.CompanionTheory.ThetaGLLen.Swap.coinv_of_intertwine (τ : Representation ℂ (Γ × G) V) (τ' : Representation ℂ (Γ × G) V')
    (ψ ψ' : Γ →* ℂˣ) (T : V ≃ₗ[ℂ] V') (θ : Γ →* Γ) (θ' : G →* G)
    (hθ : Function.Surjective θ) (hθ' : Function.Surjective θ')
    (hT : ∀ γ g v, T (τ (γ, g) v) = τ' (θ γ, θ' g) (T v)) (hψ : ∀ γ, ψ' (θ γ) = ψ γ)
    (h : HasFiniteLength (coinv τ' ψ')) : HasFiniteLength (coinv τ ψ) := by sorry
