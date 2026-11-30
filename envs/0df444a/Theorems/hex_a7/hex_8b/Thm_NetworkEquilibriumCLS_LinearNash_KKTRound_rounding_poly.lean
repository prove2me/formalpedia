-- Prove2me | Theorems.hex_a7.hex_8b.Thm_NetworkEquilibriumCLS_LinearNash_KKTRound_rounding_poly
-- name    : NetworkEquilibriumCLS.LinearNash.KKTRound.rounding_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:49:40.631355+00:00
-- url     : https://prove2.me/theorems/a78bae63-39f0-5481-85c4-a62ed65e14d6
-- title:
--   KKT rounding runs in polynomial time
-- statement:
--   Polynomial-time computability of the KKT rounding procedure (the algorithmic half of Lemma 2.2).
--
--   1. The tolerance map $x\mapsto \mathrm{enc}(\varepsilon(|x|))$, where $\varepsilon(N)=2^{-(a+3Na+1)}$ and $a=8(N+1)^2+1$, is computable in polynomial time.
--   2. There is a polynomial-time function $D$ on paired strings such that for every quadratic $p$ on $[0,1]^m$ and every list $zs$ of rationals,
--   $$D\big(\mathrm{enc}(p)\,\#\,\mathrm{enc}(zs)\big)=\mathrm{enc}\big(\mathrm{roundDecode}(p,zs)\big),$$
--   i.e. the rounding decoder (level selection among $3N+1$ dyadic levels, construction of the integer system of active constraints, Gauss–Jordan elimination, back-substitution) runs in time polynomial in the input length.
--
--   The proof of polynomial running time rests on the fact that every intermediate entry of the elimination is a ratio of minors of an integer matrix whose entries are bounded by $2^N$, so all numbers stay of polynomial bit length.
--
--   **Formalization Note** `PolyTime` is `CookPvsNP.PolyTimeComputable`; `pairCode s t` is the tagged concatenation of the two strings used by the platform's search problems; all encodings are the LinearNash binary encodings.
-- source:
--   Anagnostides, Panageas and Yan, STOC 2027 submission #653, Lemma 2.2 (p.6); Fearnley, Goldberg, Hollender and Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, arXiv:2311.13738v2, Appendix A, Lemma A.1 (p.45) — rounding of an approximate KKT point to an exact one, implemented by Definitions.Def_NetworkEquilibriumCLS_LinearNash_KKTRounding

import Mathlib
import Definitions.hex_1f.hex_52.Def_NetworkEquilibriumCLS_LinearNash_KKTRounding

namespace NetworkEquilibriumCLS.LinearNash.KKTRound
theorem rounding_poly :
    PolyTime (fun x : List Bool => encRat (roundEps x)) ∧
    ∃ D : List (Option (Bool ⊕ Bool)) → List Bool, PolyTime D ∧
      ∀ (m : ℕ) (p : Quadratic m) (zs : List ℚ),
        D (pairCode (encQuadratic p) (encList encRat zs)) = encList encRat (roundDecode p zs) := by sorry
end NetworkEquilibriumCLS.LinearNash.KKTRound
