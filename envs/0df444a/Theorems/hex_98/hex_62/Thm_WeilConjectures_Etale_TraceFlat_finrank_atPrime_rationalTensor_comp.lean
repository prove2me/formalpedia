-- Prove2me | Theorems.hex_98.hex_62.Thm_WeilConjectures_Etale_TraceFlat_finrank_atPrime_rationalTensor_comp
-- name    : WeilConjectures.Etale.TraceFlat.finrank_atPrime_rationalTensor_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:23.858608+00:00
-- url     : https://prove2.me/theorems/9862f416-765d-56c2-9498-9802d2bd6d39
-- title:
--   Lengths of local rings multiply along a flat extension at a rational point
-- statement:
--   Let $K\to R\to S$ with $S$ finite over $K$, $R\to S$ flat and $R\to K$ surjective with kernel $\mathfrak p$ (universe $0$). For a prime $\mathfrak q$ of $K\otimes_RS$, the $K$-dimension of the localization of $S$ at the contraction of $\mathfrak q$ equals that of $R_{\mathfrak p}$ times that of $(K\otimes_RS)_{\mathfrak q}$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct

theorem WeilConjectures.Etale.TraceFlat.finrank_atPrime_rationalTensor_comp {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra R K] [Module.Finite K S] [Module.Flat R S]
    (hs : Function.Surjective (algebraMap R K))
    (q : Ideal (K ⊗[R] S)) [q.IsPrime] :
    letI := RingHom.ker_isPrime (algebraMap R K)
    Module.finrank K (Localization.AtPrime (q.comap Algebra.TensorProduct.includeRight)) =
      Module.finrank K (Localization.AtPrime (RingHom.ker (algebraMap R K))) *
        Module.finrank K (Localization.AtPrime q) := by sorry
