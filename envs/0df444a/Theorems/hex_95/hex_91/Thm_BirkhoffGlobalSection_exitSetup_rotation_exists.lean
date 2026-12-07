-- Prove2me | Theorems.hex_95.hex_91.Thm_BirkhoffGlobalSection_exitSetup_rotation_exists
-- name    : BirkhoffGlobalSection.exitSetup_rotation_exists
-- status  : Proved
-- author  : @arleee
-- created : 2026-12-07T09:42:02.347567+00:00
-- url     : https://prove2.me/theorems/95918ded-a3ec-5fbc-9ee4-58d031706dad
-- title:
--   Exit setups with rotational exit map for rounded rational disks
-- statement:
--   Let $D$ be a positive elliptic rational disk bounding $K$, with collar data $C$, rounding data $S$ and rounding parameters $q$, and assume that no positive elliptic rational disk bounding $K$ has a nonconstant periodic characteristic orbit in its punctured interior. Given a centre chart of the rounded disk, there are an exit setup $X$ for $q$ and a sign $s\in\{1,-1\}$ such that
--
--   1. the leaf exit map of $X$ is a rotation,
--   $$e(\vartheta)=e^{\,i s\vartheta}\qquad(\vartheta\in\mathbb R);$$
--   2. the characteristic field $Y$ of the disk $D_2$ of $X$ points strictly outward on the collar,
--   $$\langle Y(y),y\rangle>0\qquad(\rho_1\le|y|\le1),$$
--   where $\rho_1<1$ is the radius of the source disk of the leaf data.
--
--   The exit setup contains a disk $D_2$ that agrees with the rounded disk near $K$, its leaf flow, and the boundary parametrization near $K$ (see the definition `BirkhoffGlobalSection_ConjInterface`). The rotational exit map makes leaves through antipodal directions at the centre leave through antipodal points of $K$, which is what allows the doubled disk to be parametrized by the standard sphere.
--
--   **Formalization Note** The exit map is `X.e`, the source radius is `X.L.sdf.ρ₁`, and the characteristic field in complex coordinates is `Yc`.
-- source:
--   Baker–Etnyre, Rational linking and contact geometry, https://etnyre.math.gatech.edu/preprints/papers/ratlink.pdf, proof of Theorem 5.1 (pp. 10–13), p = 2: the characteristic foliation of the rational disk and its comparison with the standard model sphere

import Definitions.hex_00.hex_32.Def_BirkhoffGlobalSection_ConjInterface
open scoped ContDiff
open BirkhoffGlobalSection BirkhoffGlobalSection.DiskDyn BirkhoffGlobalSection.Rounding BirkhoffGlobalSection.Exit BirkhoffGlobalSection.Planar

namespace BirkhoffGlobalSection

theorem exitSetup_rotation_exists {K : Set Phase} {D : PositiveEllipticRationalDisk K}
    {C : Collar D} {S : RoundSetup C}
    (hnp : ∀ D' : PositiveEllipticRationalDisk K, NoPeriodic D'.disk) (q : S.Params)
    (cc : CenterChart (S.rounded q)) :
    ∃ (X : ExitSetup q) (s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I)) ∧
      ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc X.D₂.disk y) y := by
  sorry

end BirkhoffGlobalSection
