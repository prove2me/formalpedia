-- Prove2me | Theorems.hex_48.hex_d8.Thm_BirkhoffGlobalSection_conjugateSphere_of_conjData
-- name    : BirkhoffGlobalSection.conjugateSphere_of_conjData
-- status  : Proved
-- author  : @arleee
-- created : 2026-12-07T09:42:02.886484+00:00
-- url     : https://prove2.me/theorems/48d8eef1-5e0d-5a55-9421-16868aa16f24
-- title:
--   Conjugacy data give admissible spheres through the boundary knot
-- statement:
--   Let $Q$ be conjugacy data for a rounded positive elliptic rational disk bounding $K\subset S^3$. Then $K$ is the image of the standard circle on an admissible sphere: there are admissible sphere data $(f,N)$ with
--   $$f(K_0)=K ,$$
--   where $K_0=S^3\cap\{y_1=y_3=0\}$ is the equator of the standard sphere $S_0$.
--
--   The map $f$ parametrizes the doubled, rounded disk by $S_0$, sending meridians to characteristic leaves; admissibility means that the tubular Jacobian is positive along $S_0$ and that the contact form pulls back to a smooth, even, positive multiple of the standard one, on tangent vectors and on $N$ (definition `BirkhoffGlobalSection_AdmissibleSphere`).
--
--   **Formalization Note** The conclusion is `TopLevel.ConjugateSphere K`.
-- source:
--   Baker–Etnyre, Rational linking and contact geometry, https://etnyre.math.gatech.edu/preprints/papers/ratlink.pdf, proof of Theorem 5.1 (pp. 10–13), p = 2: the characteristic foliation of the rational disk and its comparison with the standard model sphere

import Definitions.hex_00.hex_32.Def_BirkhoffGlobalSection_ConjInterface
open scoped ContDiff
open BirkhoffGlobalSection BirkhoffGlobalSection.DiskDyn BirkhoffGlobalSection.Rounding BirkhoffGlobalSection.Exit BirkhoffGlobalSection.Planar

namespace BirkhoffGlobalSection

theorem conjugateSphere_of_conjData {K : Set Phase} {D : PositiveEllipticRationalDisk K}
    {C : Collar D} {RS : RoundSetup C} {q : RS.Params} (Q : Conj.ConjData q) :
    TopLevel.ConjugateSphere K := by
  sorry

end BirkhoffGlobalSection
