-- Prove2me | Theorems.hex_7c.hex_fb.Thm_MoserTardos_pE_mul_of_split
-- name    : MoserTardos.pE_mul_of_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:23.163495+00:00
-- url     : https://prove2.me/theorems/7cfb1be9-764d-465f-ac6a-e5bd7da808bb
-- title:
--   Moser Tardos: p E mul of split
-- statement:
--   Functions of disjoint sets of coordinates are uncorrelated.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L49-L83
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L49-L83

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}

theorem MoserTardos.pE_mul_of_split (hQ : IsPMF Q) (p : κ → Prop) [DecidablePred p] (f g : (κ → α) → ℝ)
    (hf : ∀ T T', (∀ k, p k → T k = T' k) → f T = f T')
    (hg : ∀ T T', (∀ k, ¬ p k → T k = T' k) → g T = g T') :
    pE Q (fun T => f T * g T) = pE Q f * pE Q g := by sorry
