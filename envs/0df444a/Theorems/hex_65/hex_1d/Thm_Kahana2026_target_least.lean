-- Prove2me | Theorems.hex_65.hex_1d.Thm_Kahana2026_target_least
-- name    : Kahana2026.target_least
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:57:29.307744+00:00
-- url     : https://prove2.me/theorems/651dcde1-ad72-5062-932a-a0b1f06074af
-- title:
--   Definition 6 and eq. (10): the computed target is the least lambda >= RRS passing a prefix test
-- statement:
--   tau_i >= RRS_i, some prefix length h in [1, m] passes V([h]) + (h-1) tau_i >= h Prop_i, and every lambda >= RRS_i passing some prefix test satisfies tau_i <= lambda.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Definition 6, equation (10)

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem target_least {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a) (i : I) :
    rrsOf (Fintype.card I) m (rv u i) ≤ tau u i ∧
    (∃ h ∈ Finset.Icc 1 m, (h : ℝ) * propShare u i ≤ pre (rv u i) h + ((h : ℝ) - 1) * tau u i) ∧
    ∀ lam : ℝ, rrsOf (Fintype.card I) m (rv u i) ≤ lam →
      (∃ h ∈ Finset.Icc 1 m, (h : ℝ) * propShare u i ≤ pre (rv u i) h + ((h : ℝ) - 1) * lam) →
      tau u i ≤ lam := by
  sorry

end Kahana2026
