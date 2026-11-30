-- Prove2me | Theorems.hex_9d.hex_0d.Thm_MoserTardos_pProb_comp_injective
-- name    : MoserTardos.pProb_comp_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:26.40298+00:00
-- url     : https://prove2.me/theorems/9d0d1f25-6c81-4f35-9a65-cda7ace0bfd0
-- title:
--   Moser Tardos: p Prob comp injective
-- statement:
--   Reading the coordinates along an injective map gives the pulled-back product law.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L122-L153
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L122-L153

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}

theorem MoserTardos.pProb_comp_injective {ι : Type*} [Fintype ι] [DecidableEq ι] (hQ : IsPMF Q)
    (g : ι → κ) (hg : Function.Injective g) (S : (ι → α) → Prop) :
    pProb Q (fun T => S (T ∘ g)) = pProb (fun i => Q (g i)) S := by sorry
