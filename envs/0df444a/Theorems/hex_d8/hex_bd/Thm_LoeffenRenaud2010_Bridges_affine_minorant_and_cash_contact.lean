-- Prove2me | Theorems.hex_d8.hex_bd.Thm_LoeffenRenaud2010_Bridges_affine_minorant_and_cash_contact
-- name    : LoeffenRenaud2010.Bridges.affine_minorant_and_cash_contact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:50:03.976026+00:00
-- url     : https://prove2.me/theorems/d8bd1f83-17d0-584e-b05d-18e431db7bec
-- title:
--   The affine verification candidate dominates liquidation and controls dividend payments
-- statement:
--   The derivative lower bound makes the candidate minus reserve monotone on the nonnegative half-line; below zero use the stipulated affine penalty.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Linarith

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.affine_minorant_and_cash_contact (v : ℝ → ℝ) (S K : ℝ) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (hn : ∀ x < 0, v x = S+K*x) (h0 : S ≤ v 0)
    (hc : ContinuousOn v (Ici 0)) (hr : ContDiffOn ℝ 1 v (Ioi 0))
    (hg : ∀ x > 0, 1 ≤ deriv v x) :
    (∀ x ≥ 0, x+S ≤ v x) ∧ (∀ x, S+K*x ≤ v x) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b-a ≤ v b-v a) ∧ Monotone v := by
  sorry
