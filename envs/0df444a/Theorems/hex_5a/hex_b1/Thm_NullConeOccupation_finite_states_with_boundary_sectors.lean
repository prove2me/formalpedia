-- Prove2me | Theorems.hex_5a.hex_b1.Thm_NullConeOccupation_finite_states_with_boundary_sectors
-- name    : NullConeOccupation.finite_states_with_boundary_sectors
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T00:59:11.772351+00:00
-- url     : https://prove2.me/theorems/5ab11a6c-1afe-41c9-aa27-080f37f6d23e
-- title:
--   Finite state count for bounded occupations in finite boundary sectors
-- statement:
--   There are finitely many boundary sectors, each with finitely many basis labels and its own finite excitation budget. Suppose all mode costs have a positive lower bound and only finitely many modes can be excited in each sector. Then finitely many combined boundary and occupation basis states meet their sector's budget.
-- source:
--   Ric Fulop’s fuzzy null-cone model, occupation cutoff and finite corner sectors. This is the conditional state-counting step for the finite-resolution model. It uses the common finite occupation sublevel criterion with Edwin Rosero; the gravitational origin of a cutoff is a separate premise. https://github.com/ricfulop/fuzzy-null-cone-gravity/blob/49de5fa7956dad447414c95726f53d5a2597136a/paper.tex#L77

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma

theorem NullConeOccupation.finite_states_with_boundary_sectors {ι σ : Type*} [Finite σ] (d : σ → ℕ) (freq : ι → ℝ)
    (budget : σ → ℝ) (c : ℝ) (hc : 0 < c) (floor : ∀ i, c ≤ freq i)
    (modes : ∀ s, Finite {i : ι // freq i ≤ budget s}) :
    Finite ((s : σ) × (Fin (d s) ×
      {n : ι →₀ ℕ // n.sum (fun i k => (k : ℝ) * freq i) ≤ budget s})) := by sorry
