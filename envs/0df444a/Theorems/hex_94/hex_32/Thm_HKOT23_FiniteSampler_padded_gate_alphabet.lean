-- Prove2me | Theorems.hex_94.hex_32.Thm_HKOT23_FiniteSampler_padded_gate_alphabet
-- name    : HKOT23.FiniteSampler.padded_gate_alphabet
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T18:21:49.905439+00:00
-- url     : https://prove2.me/theorems/9432f695-a9b2-5aef-9420-1d647a506fc2
-- title:
--   Power-of-two lazy gate alphabet
-- statement:
--   Embed a finite labeled move set and its inverse pairing in a binary alphabet padded with at least half identity codes.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

theorem HKOT23.FiniteSampler.padded_gate_alphabet (J : Type*) [Fintype J] [Nonempty J] (inv : Equiv.Perm J) :
    ∃ (h : ℕ) (emb : J ↪ Qubits h) (perm : Equiv.Perm (Qubits h)),
      2*Fintype.card J ≤ 2^h ∧ 2^h ≤ 4*Fintype.card J ∧
      (∀ j, perm (emb j) = emb (inv j)) ∧
      ∀ w, w ∉ Set.range emb → perm w=w := by sorry
