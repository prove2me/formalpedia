-- Prove2me | Theorems.hex_ac.hex_b2.Thm_CityPSS_pss_tight
-- name    : CityPSS.pss_tight
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:53.902546+00:00
-- url     : https://prove2.me/theorems/acb2cd47-6c65-531a-ba21-3e12a4442cea
-- title:
--   PSS is tightly secure
-- statement:
--   Let $f$ be an automorphism of a finite commutative group $G$, $M,W,\Gamma$ finite sets ($\Gamma$ nonempty), $R_s$ a finite additive group and $\mathrm{enc}:G\to W\times R_s\times\Gamma$ a bijection. In PSS with random oracles $h:M\times R_s\to W$ and $g:W\to R_s\times\Gamma$, let $A$ be a forger making at most $q_H$ queries to $h$ and $g$ together and at most $q_S$ signing queries (each signature uses a fresh uniform salt). Then
--   $$\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathrm{PSS}}(A)\le\mathrm{Adv}^{\mathrm{ow}}_f(\mathrm{pssRed}(A))+3\,(q_S+q_H+1)^2\Big(\frac1{|R_s|}+\frac1{|W|}\Big),$$
--   where $\mathrm{Adv}^{\mathrm{ow}}_f(I)=\Pr_{\omega,x}[I_\omega(f(x))=x]$ for uniform $x\in G$ and $\mathrm{pssRed}$ is the fixed Bellare–Rogaway reduction of the definition file, which lazily programs $h$ and $g$ so that each hash point has image $y\cdot f(u)$ and each signed point has image $f(x)$ for known $u,x$, and outputs $\sigma^*u^{-1}$.
-- source:
--   M. Bellare, P. Rogaway, The exact security of digital signatures: how to sign with RSA and Rabin, EUROCRYPT 1996, https://doi.org/10.1007/3-540-68339-9_34 (full version: https://cseweb.ucsd.edu/~mihir/papers/exactsigs.html), Theorem 4.1 ($\varepsilon'\ge\varepsilon-3(q_{sig}+q_{hash})^2(2^{-k_0}+2^{-k_1})$); the $+1$ counts the verification queries

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS

/-- **PSS is tightly secure (BR96, Theorem 4.1).** For every automorphism `f`, encoding
`enc : G ≃ W × Rs × Γ`, budgets `qH` (queries to `h` and `g` together) and `qS`, and
every forger `A`,
```
Adv^{euf-cma}_{PSS}(A) ≤ Adv^{ow}_f(pssRed f enc qH qS A)
    + 3 (qS + qH + 1)² (1/|Rs| + 1/|W|).
```
(The `+ 1` accounts for the verification queries of the forgery, which BR96 count in `qH`.) -/
theorem pss_tight {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs W Γ : Type}
    [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [AddCommGroup Rs] [Fintype W]
    [DecidableEq W] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]
    (f : G ≃* G) (enc : G ≃ W × Rs × Γ) (qH qS : ℕ)
    (A : OAdv (PSSQ M Rs W) (PSSR G Rs W Γ) (M × G)) :
    advPSS f enc qH qS A ≤ advOW f (pssRed f enc qH qS A) +
      3 * ((qS : ℝ) + qH + 1) ^ 2 * (1 / Fintype.card Rs + 1 / Fintype.card W) := by
  sorry

end CityPSS
