-- Prove2me | Theorems.hex_b5.hex_e4.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_projectiveLineKummerMap
-- name    : WeilConjectures.PoincareDuality.TraceFK.isIso_projectiveLineKummerMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:19.54026+00:00
-- url     : https://prove2.me/theorems/b5e4d495-211d-5c4d-aead-9f0d5b58bc91
-- title:
--   The Kummer map of the projective line is an isomorphism
-- statement:
--   Here `projectiveLineKummerMap` is the map $\mathbb Z/m\to R^2\pi_*\mu_m$ on $\mathbb P^1_A$ given by the Kummer class of $\mathcal O(1)$, for $m$ invertible and a primitive $m$-th root of unity $\zeta$ in $A$. For $A$ of finite type over a perfect field, `projectiveLineKummerMap` is an isomorphism $\mathbb Z/m\cong R^2\pi_*\mu_m$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open GrothendieckTopology
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.isIso_projectiveLineKummerMap
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A)) :
    IsIso (projectiveLineKummerMap A m hζ hu hm) := by sorry
