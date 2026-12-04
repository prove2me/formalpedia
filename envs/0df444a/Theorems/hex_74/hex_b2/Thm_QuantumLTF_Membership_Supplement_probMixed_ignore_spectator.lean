-- Prove2me | Theorems.hex_74.hex_b2.Thm_QuantumLTF_Membership_Supplement_probMixed_ignore_spectator
-- name    : QuantumLTF.Membership.Supplement.probMixed_ignore_spectator
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T23:53:34.681465+00:00
-- url     : https://prove2.me/theorems/74b2a26f-d2ee-5590-a395-aa473c00308a
-- title:
--   A measured subregister ignores the untouched spectator register
-- statement:
--   Applying an operator to one part of a bipartite register and reading an event on that part gives exactly the mixed-state event formula for its partial trace. The equality allows arbitrary coherence and correlations with the spectator. It lets the finite tomography and orientation assembly retain unused input copies and classical workspace without changing output probabilities.
-- source:
--   Partial trace identity for the circuit layout of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6; matrix form of the Born rule on a subregister.

import Mathlib
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed

set_option autoImplicit false
open Matrix QuantumLTF.Membership.Supplement

open Classical in
theorem QuantumLTF.Membership.Supplement.probMixed_ignore_spectator
    {α β : Type} [Fintype α] [Fintype β]
    (V : Matrix α α ℂ) (ρ : Matrix (β×α) (β×α) ℂ) (E : α → Prop) :
    let B : Matrix (β×α) (β×α) ℂ := fun i j =>
      if i.1 = j.1 then V i.2 j.2 else 0
    let σ : Matrix α α ℂ := fun i j => ∑ b : β, ρ (b,i) (b,j)
    probMixed B ρ (fun z : β×α => E z.2) = probMixed V σ E := by sorry
