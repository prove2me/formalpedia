-- Prove2me | Theorems.hex_aa.hex_c1.Thm_NullConeGravity_graviton_pair_connected_oscillator
-- name    : NullConeGravity.graviton_pair_connected_oscillator
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T21:48:50.755554+00:00
-- url     : https://prove2.me/theorems/aac12350-51a6-4400-98ed-495129e87822
-- title:
--   Connected graviton-pair correlation in the radial oscillator model
-- statement:
--   In the finite-particle oscillator model of Eq. (4.32), the connected rotated vacuum correlation vanishes for distinct radial modes. For a matching mode $k$ it equals the radial summand $2(\Delta q_k)^4 e^{-2ik/s}$ with $s>0$. The sum over the first $N$ modes is therefore the partial radial series, and its limit is $\operatorname{Li}_2(e^{-2i/s})/(2s^2)$ as in Eq. (4.33).
-- source:
--   Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eqs. (4.32)–(4.33) and Figure 21. https://arxiv.org/html/2611.34924v1#S4.E33

import Definitions.hex_59.hex_b8.Def_NullConeRadial_entry
import Theorems.hex_c1.hex_b9.Thm_NullConeGravity_graviton_pair_closed_form
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter NullConeGravity
open scoped Topology

theorem NullConeGravity.graviton_pair_connected_oscillator {s : ℝ} (hs : 0 < s) :
    (∀ (N : ℕ) (i j : Fin N), NullConeRadial.entry s i j = if i = j then pairTerm s j else 0) ∧
    (∀ N : ℕ, (∑ i : Fin N, ∑ j : Fin N, NullConeRadial.entry s i j) =
      ∑ k ∈ Finset.range N, pairTerm s k) ∧
    Tendsto (fun N => ∑ i : Fin N, ∑ j : Fin N, NullConeRadial.entry s i j) atTop
      (𝓝 (dilog (Complex.exp (-2 * Complex.I / (s : ℂ))) / (2 * (s : ℂ) ^ 2))) := by sorry
