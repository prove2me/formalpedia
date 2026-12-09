-- Prove2me | Theorems.hex_ce.hex_e9.Thm_HKOT23_FiniteSampler_batch_seed_coordinates
-- name    : HKOT23.FiniteSampler.batch_seed_coordinates
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:54:01.548066+00:00
-- url     : https://prove2.me/theorems/cee99729-4f1d-5f2b-b8b6-5deb00e55dae
-- title:
--   Independent seed coordinates for batch walk sampling
-- statement:
--   The global seed decomposes exactly into copy, step, and code-bit coordinates with disjoint locations.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

theorem HKOT23.FiniteSampler.batch_seed_coordinates (m L h : ℕ) :
    ∃ (seed : Qubits (m*L*h) ≃ (Fin m → Qubits (L*h)))
      (loc : Fin m → Fin L → Fin h ↪ Fin (m*L*h)),
      (∀ r j t i, seed r j (finProdFinEquiv (t,i)) = r (loc j t i)) ∧
      (∀ j t i j' t' i', loc j t i = loc j' t' i' → j=j' ∧ t=t' ∧ i=i') := by sorry
