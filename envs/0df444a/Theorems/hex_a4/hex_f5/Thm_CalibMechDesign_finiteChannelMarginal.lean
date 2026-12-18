-- Prove2me | Theorems.hex_a4.hex_f5.Thm_CalibMechDesign_finiteChannelMarginal
-- name    : CalibMechDesign.finiteChannelMarginal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:34:27.29988+00:00
-- url     : https://prove2.me/theorems/a4f59f9d-f318-5386-8bd8-99e060e55fbf
-- title:
--   Marginalizing private draws in a finite sequential mechanism
-- statement:
--   At each date let $K_i$ be a stochastic kernel for a visible output and a hidden draw, given the input, earlier inputs, feedback, outputs and private draws. There are visible-output kernels $k_i$ for which, along every history,
--   $$\prod_{i<T} k_i(b_i)=\sum_{m^T}\prod_{i<T} K_i(b_i,m_i).$$
--
--   If a step always gives the distinguished output $b_0$ in every private history, the visible kernel does so as well, even at a zero-mass prefix. The identity permits removing fictitious private messages from a finite dynamic mechanism.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix D.3.1, proof of Theorem D.1, Steps 1–2, pp. 69–71. Marginalization of fictitious draws for finite alphabets.

import Mathlib
open Finset Classical

theorem CalibMechDesign.finiteChannelMarginal {U A B M : Type*} [Fintype B] [Fintype M] (b0 : B)
    (K : (n : ℕ) → (Fin n → U) → (Fin n → A) → (Fin n → B) → (Fin n → M) → U → B → M → ℝ)
    (hK : ∀ n u a b m v, (fun x : B × M => K n u a b m v x.1 x.2) ∈ stdSimplex ℝ (B × M)) :
    ∃ k : (n : ℕ) → (Fin n → U) → (Fin n → A) → (Fin n → B) → U → B → ℝ,
      (∀ n u a b v, k n u a b v ∈ stdSimplex ℝ B) ∧
      (∀ n (u : Fin n → U) (a : Fin n → A) (b : Fin n → B),
        (∏ i : Fin n, k i.val (fun l => u (l.castLE i.isLt.le)) (fun l => a (l.castLE i.isLt.le))
          (fun l => b (l.castLE i.isLt.le)) (u i) (b i)) =
        ∑ m : Fin n → M, ∏ i : Fin n, K i.val (fun l => u (l.castLE i.isLt.le))
          (fun l => a (l.castLE i.isLt.le)) (fun l => b (l.castLE i.isLt.le))
          (fun l => m (l.castLE i.isLt.le)) (u i) (b i) (m i)) ∧
      ∀ n u a b v (hn : ∀ m y j, y ≠ b0 → K n u a b m v y j = 0),
        ∀ y, k n u a b v y = if y = b0 then 1 else 0 := by sorry
