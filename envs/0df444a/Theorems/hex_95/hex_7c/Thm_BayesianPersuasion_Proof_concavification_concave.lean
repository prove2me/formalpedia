-- Prove2me | Theorems.hex_95.hex_7c.Thm_BayesianPersuasion_Proof_concavification_concave
-- name    : BayesianPersuasion.Proof.concavification_concave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T09:06:40.092941+00:00
-- url     : https://prove2.me/theorems/957c23be-ff86-5f6b-b2d9-71225caec23c
-- title:
--   Proof: concavification concave
-- statement:
--   The Proof construction uses the concavification concave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/bayesian-persuasion-lean/blob/6bb350283717128bcd625daf93da18fe199e13d9/BayesianPersuasion/Attainment.lean#L190-L200
-- source:
--   https://github.com/Arthur742Ramos/bayesian-persuasion-lean/blob/6bb350283717128bcd625daf93da18fe199e13d9/BayesianPersuasion/Attainment.lean#L190-L200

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

theorem BayesianPersuasion.Proof.concavification_concave :
    ConcaveOn ℝ (probabilitySimplex Ω) (concavification u v) := by sorry
