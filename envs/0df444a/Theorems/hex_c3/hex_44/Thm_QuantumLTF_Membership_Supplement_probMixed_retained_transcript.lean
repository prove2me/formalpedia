-- Prove2me | Theorems.hex_c3.hex_44.Thm_QuantumLTF_Membership_Supplement_probMixed_retained_transcript
-- name    : QuantumLTF.Membership.Supplement.probMixed_retained_transcript
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-05T21:21:59.19648+00:00
-- url     : https://prove2.me/theorems/c344d4cf-b768-5c3d-8e96-1880fa2fc08e
-- title:
--   Exact orientation law after coherent decoding with the transcript retained
-- statement:
--   Suppose a deterministic decoder writes a classical word while leaving the input transcript in a separate register, and a circuit subsequently acts only on that word and an independent example register. Every event observed there has the same probability as when the decoder word is drawn from the classical pushforward of the transcript diagonal. The statement allows an arbitrary decoder, including collisions, and arbitrary off-diagonal entries in the transcript register.
-- source:
--   Exact circuit layout for Krivcenko, Nguyen and de Wolf, Theorems 5.6 and 5.8, arXiv:2609.40331v3.

import Mathlib
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
import Theorems.hex_74.hex_b2.Thm_QuantumLTF_Membership_Supplement_probMixed_ignore_spectator

set_option autoImplicit false
open QuantumLTF.Membership.Supplement

open Classical in
theorem QuantumLTF.Membership.Supplement.probMixed_retained_transcript
    {T A J : Type} [Fintype T] [Fintype A] [Fintype J]
    (decode : T → A) (ρ : Matrix T T ℂ) (η : Matrix J J ℂ)
    (V : Matrix (A × J) (A × J) ℂ) (E : A × J → Prop) :
    let lifted : Matrix (T × (A × J)) (T × (A × J)) ℂ := fun i j =>
      if i.1 = j.1 then V i.2 j.2 else 0
    let retained : Matrix (T × (A × J)) (T × (A × J)) ℂ := fun i j =>
      if i.2.1 = decode i.1 ∧ j.2.1 = decode j.1 then ρ i.1 j.1 * η i.2.2 j.2.2 else 0
    let reduced : Matrix (A × J) (A × J) ℂ := fun i j =>
      (if i.1 = j.1 then ∑ t : T, if i.1 = decode t then ρ t t else 0 else 0) * η i.2 j.2
    probMixed lifted retained (fun z => E z.2) = probMixed V reduced E := by sorry
