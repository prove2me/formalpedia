-- Prove2me | Theorems.hex_71.hex_da.Thm_LeblSCV_CR_complexification_local
-- name    : LeblSCV.CR.complexification_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:09:51.835273+00:00
-- url     : https://prove2.me/theorems/71da94f6-3266-444e-b1fe-82e477e0bbba
-- title:
--   Local complexification of a real-analytic function (Proposition 3.1.3, local step)
-- statement:
--   **Local complexification of a real-analytic function** (the local step of the proof of Proposition 3.1.3 in Lebl's *Tasty Bits*).
--
--   Let $\iota$ be a finite index set and view $\mathbb{R}^\iota \subset \mathbb{C}^\iota$ through the natural inclusion $x \mapsto (x_i + 0\,i)_{i \in \iota}$. Let $f : \mathbb{R}^\iota \to \mathbb{C}$ be real-analytic at a point $x_0$, that is, $f$ equals a convergent power series in $x - x_0$ on a neighbourhood of $x_0$. Then there are a convex open set $V \subset \mathbb{C}^\iota$ with $x_0 \in V$ and a holomorphic function $F : V \to \mathbb{C}$ such that
--
--   $$
--   F(x) = f(x) \qquad \text{for every } x \in \mathbb{R}^\iota \text{ with } x \in V .
--   $$
--
--   Substituting complex values for the real variables in the power series of $f$ at $x_0$ produces a series that still converges near $x_0$; this is the local content of complexification. It is the basic device for treating real-analytic functions and real-analytic hypersurfaces with holomorphic tools, used in Propositions 3.1.3 and 3.1.5 and in the proof of Severi's theorem (Theorem 3.2.9).
--
--   **Formalization Note** Real-analyticity at $x_0$ is Mathlib's `AnalyticAt ℝ f x₀`, and holomorphy of $F$ is stated in the stronger form `AnalyticOnNhd ℂ F V` (locally a convergent complex power series), which implies complex differentiability on $V$. The index type is an arbitrary finite type, so the lemma applies directly to index sets such as the $2n$ real coordinates of $\mathbb{C}^n$.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/, Chapter 3, Proposition 3.1.3 (Complexification part I), p. 105, local step of the proof (power series at a point of U extended to complex arguments)

import Mathlib

namespace LeblSCV.CR

/-- Local complexification (Lebl, Proposition 3.1.3, p. 105, local step of the proof): a
function that is real-analytic at `x₀ ∈ ℝ^ι` agrees on the real points near `x₀` with a
holomorphic function on a convex open neighbourhood of `x₀` in `ℂ^ι`. -/

theorem complexification_local {ι : Type} [Fintype ι] (f : (ι → ℝ) → ℂ) (x₀ : ι → ℝ)
    (hf : AnalyticAt ℝ f x₀) :
    ∃ (V : Set (ι → ℂ)) (F : (ι → ℂ) → ℂ), IsOpen V ∧ Convex ℝ V ∧
      (fun i => (x₀ i : ℂ)) ∈ V ∧ AnalyticOnNhd ℂ F V ∧
      ∀ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ V → F (fun i => (x i : ℂ)) = f x := by sorry

end LeblSCV.CR
