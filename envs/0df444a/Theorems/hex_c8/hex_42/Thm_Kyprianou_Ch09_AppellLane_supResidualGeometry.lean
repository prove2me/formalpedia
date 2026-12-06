-- Prove2me | Theorems.hex_c8.hex_42.Thm_Kyprianou_Ch09_AppellLane_supResidualGeometry
-- name    : Kyprianou.Ch09.AppellLane.supResidualGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:37:53.379881+00:00
-- url     : https://prove2.me/theorems/c8426cf1-fab4-5997-991f-8ceeb43eee34
-- title:
--   Running supremum after first weak contact
-- statement:
--   Let $f$ start at zero, be right-continuous and be bounded above on finite intervals. Let $0\le t\le T<\infty$ and let $G$ compute the finite running supremum on such paths. For the shifted increment path $f_t(u)=f(t+u)-f(t)$, $$ f(t)+G(f_t,T-t)\le G(f,T). $$ Equality holds if $t$ is the first weak passage time of $f$ above any real level $a$.
-- source:
--   Kyprianou (2006), Chapter 9, Lemma 9.9 (supporting lemma).

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact
import Theorems.hex_af.hex_36.Thm_Kyprianou_Ch09_AppellLane_splitSupAtWeakContact
set_option autoImplicit false
open Set
open scoped NNReal

/-- The suffix snapshot lies below the full maximum, with equality once the
stopping time is the actual first weak passage before the sampled horizon. -/

theorem Kyprianou.Ch09.AppellLane.supResidualGeometry (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hG : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t))
    (f : ℝ≥0 → ℝ) (hf : f 0 = 0)
    (hRC : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddAbove (f '' Iic t))
    (t T : ℝ≥0) (ht : t ≤ T) :
    let D := fun s : ℝ≥0 => f (t+s) - f t
    let S := G (f,(T : WithTop ℝ≥0))
    let R := f t + G (D,((T-t : ℝ≥0) : WithTop ℝ≥0))
    R ≤ S ∧ ∀ a : ℝ,
      sInf {v : WithTop ℝ≥0 | ∃ s : ℝ≥0, a ≤ f s ∧ v = (s : WithTop ℝ≥0)} =
        (t : WithTop ℝ≥0) → R = S := by sorry
