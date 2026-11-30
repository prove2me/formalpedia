-- Prove2me | Theorems.hex_6b.hex_b8.Thm_BayesianPersuasion_Proof_optimal_signal
-- name    : BayesianPersuasion.Proof.optimal_signal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T09:03:52.112646+00:00
-- url     : https://prove2.me/theorems/6bb87523-30fa-4a69-80d8-d431fcef473f
-- title:
--   Proof: optimal signal
-- statement:
--   The Proof construction uses the optimal signal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/bayesian-persuasion-lean/blob/6bb350283717128bcd625daf93da18fe199e13d9/BayesianPersuasion/Attainment.lean#L163-L174
-- source:
--   https://github.com/Arthur742Ramos/bayesian-persuasion-lean/blob/6bb350283717128bcd625daf93da18fe199e13d9/BayesianPersuasion/Attainment.lean#L163-L174

module
public import Definitions.hex_4f.hex_98.Def_BayesianPersuasion_Signals
public import Definitions.hex_67.hex_20.Def_BayesianPersuasion_CompactHull
public import Mathlib.Analysis.Convex.Jensen
public import Definitions.hex_f3.hex_e6.Def_BayesianPersuasion_Attainment
set_option autoImplicit true
@[expose] public section
public section
universe uΩ uA
open Set Finset
open BayesianPersuasion
variable {Ω : Type uΩ} {A : Type uA} [Fintype Ω]
open BayesianPersuasion.Proof
variable [TopologicalSpace A] [CompactSpace A] [Nonempty A] [T2Space A]
variable (u v : A → Ω → ℝ)
variable (hu : ∀ ω, Continuous (fun a => u a ω))
variable (hv : ∀ ω, Continuous (fun a => v a ω))
include hu hv

theorem BayesianPersuasion.Proof.optimal_signal (p : Belief Ω) (hp : FullSupport p) :
    ∃ (k : ℕ) (_ : k ≤ Fintype.card Ω + 2) (π : Signal Ω k),
      signalValue u v p π = concavification u v p.val ∧
      ∀ (m : ℕ) (σ : Signal Ω m), signalValue u v p σ ≤ signalValue u v p π := by sorry
