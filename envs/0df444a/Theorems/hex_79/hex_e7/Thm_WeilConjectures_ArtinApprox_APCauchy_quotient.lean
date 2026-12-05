-- Prove2me | Theorems.hex_79.hex_e7.Thm_WeilConjectures_ArtinApprox_APCauchy_quotient
-- name    : WeilConjectures.ArtinApprox.APCauchy.quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:48.230321+00:00
-- url     : https://prove2.me/theorems/79e7af99-d8b8-564f-a4e9-1a493f06d981
-- title:
--   Cauchy approximation passes to quotients
-- statement:
--   `APCauchy I` says: if $z_k\in A^N$ satisfy $z_{k+1}-z_k\in I^k$ and $f(z_k)\in I^k$ for a finite polynomial system $f$, then for every $c$ there is a solution $y$ with $y\equiv z_c$ modulo $I^c$. For $A$ noetherian, `APCauchy I` implies `APCauchy (I(A/J))` for every ideal $J$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 51.2 (tag 00IN), Artin–Rees, p. 121. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e7.hex_f0.Def_WeilConjectures_ArtinApprox_ReductionCauchy

open WeilConjectures
open WeilConjectures.ArtinApprox
open MvPolynomial IsLocalRing
universe u v w
variable {A : Type u} [CommRing A]

theorem WeilConjectures.ArtinApprox.APCauchy.quotient [IsNoetherianRing A] {I : Ideal A} (h : APCauchy I) (J : Ideal A) :
    APCauchy (I.map (Ideal.Quotient.mk J)) := by sorry
