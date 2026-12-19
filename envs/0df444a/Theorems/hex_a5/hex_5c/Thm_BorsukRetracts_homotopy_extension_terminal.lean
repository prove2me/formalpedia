-- Prove2me | Theorems.hex_a5.hex_5c.Thm_BorsukRetracts_homotopy_extension_terminal
-- name    : BorsukRetracts.homotopy_extension_terminal
-- status  : Proved
-- author  : @xinshubabylon
-- created : 2026-12-18T12:36:55.780791+00:00
-- url     : https://prove2.me/theorems/a55c9123-53d1-5aab-8bda-df3790a829be
-- title:
--   Terminal-time form of Borsuk’s homotopy extension theorem
-- statement:
--   Let $X$ be metrizable, let $A\subseteq X$ be closed, and let $Y$ be an absolute neighborhood extensor for metrizable spaces. Suppose $f_1:X\to Y$ is continuous and $H:A\times[0,1]\to Y$ is a continuous homotopy satisfying $H(a,1)=f_1(a)$ for every $a\in A$. Then there is a continuous extension $H':X\times[0,1]\to Y$ such that
--
--   $$
--   H'(x,1)=f_1(x)\quad(x\in X),\qquad H'(a,t)=H(a,t)\quad(a\in A,\ t\in[0,1]).
--   $$
--
--   This terminal-time form complements the usual initial-time homotopy extension theorem and allows a homotopy to be extended while fixing its final map on all of $X$.
-- source:
--   Derived by time reversal from Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III, Homotopy Extension Theorem; formal parent: https://prove2.me/theorems/f84ca6fb-52af-5976-8d24-539c275d4dcd

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.Homotopy.Basic

universe u v

namespace BorsukRetracts

/-- Homotopy extension when the map at the terminal time is prescribed. -/
theorem homotopy_extension_terminal
    {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {Y : Type v} [TopologicalSpace Y] (hY : IsANE ClassMetrizable.{u} Y)
    {A : Set X} (hA : IsClosed A)
    (f₁ : C(X, Y))
    (H : C(A × Set.Icc (0 : ℝ) 1, Y))
    (hH₁ : ∀ a : A, H (a, ⟨1, by norm_num⟩) = f₁ a) :
    ∃ H' : C(X × Set.Icc (0 : ℝ) 1, Y),
      (∀ x : X, H' (x, ⟨1, by norm_num⟩) = f₁ x) ∧
      (∀ (a : A) (t : Set.Icc (0 : ℝ) 1), H' (a.1, t) = H (a, t)) := by
  sorry

end BorsukRetracts
