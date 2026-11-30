-- Prove2me | Theorems.hex_bb.hex_fa.Thm_NullConeLastCut_two_area_signed_swap_amplitude
-- name    : NullConeLastCut.two_area_signed_swap_amplitude
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:12:41.355597+00:00
-- url     : https://prove2.me/theorems/bbfa0f7c-3c09-5304-bd1a-6d3ae40599a8
-- title:
--   Signed finite-cut amplitude in SHIN09's two-area swap model
-- statement:
--   Let $r,n$ be natural numbers with $1\le n\le r$. Retain $r$ labels in the first area band and $n$ in the second. Pair labels from opposite bands when their indices agree, and let the compressed swap have matrix entries $1$ on these pairs and $0$ elsewhere. In the two-copy space let $O$ be minus the tensor square of this swap and let $B$ be diagonal, with phase $1$ when the right label lies in the first band and $e^{i}$ when it lies in the second. Put $w=e^{-3}$ and $\delta=1-\cos(1)$. Give each equal-label pair coefficient $\sqrt w$ in the unnormalized vector $v$, with zero coefficients on the other pairs. For $X=B^*OB-O-\frac{\delta}{2}I$, the signed amplitude obeys
--
--   $$
--   \operatorname{Re}\langle v,Xv\rangle = \frac{w\delta(3n-r)}2.
--   $$
-- source:
--   Null-cone amplitude verification project (SHIN09-git), Closing the last cut in null-cone quantum gravity, v0.2.0, re-examination §2. https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/blob/44df2c1e4915c0e654dd5907d91b775e83f31326/phase2/RECHECK.md#L40-L58

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

open scoped BigOperators

theorem NullConeLastCut.two_area_signed_swap_amplitude
    (r n : ℕ) (hn : 0 < n) (hr : n ≤ r) :
    let Label := Sum (Fin r) (Fin n)
    let weight : ℝ := Real.exp (-3)
    let delta : ℝ := 1 - Real.cos 1
    let matched : Label → Label → Bool := fun i j =>
      match i, j with
      | .inl a, .inr b => decide (a.val = b.val)
      | .inr b, .inl a => decide (a.val = b.val)
      | _, _ => false
    let phase : Label → ℂ := fun i =>
      match i with
      | .inl _ => 1
      | .inr _ => Complex.exp Complex.I
    let v : Label × Label → ℂ := fun p =>
      if p.1 = p.2 then (Real.sqrt weight : ℂ) else 0
    let O : (Label × Label) → (Label × Label) → ℂ := fun p q =>
      if matched p.1 q.1 && matched p.2 q.2 then -1 else 0
    let X : (Label × Label) → (Label × Label) → ℂ := fun p q =>
      (star (phase p.2) * phase q.2 - 1) * O p q -
        (if p = q then (delta : ℂ) / 2 else 0)
    (∑ p : Label × Label, ∑ q : Label × Label, star (v p) * X p q * v q).re =
      weight * delta * (3 * (n : ℝ) - (r : ℝ)) / 2 := by sorry
