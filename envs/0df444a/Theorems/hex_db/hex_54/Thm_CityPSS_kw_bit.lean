-- Prove2me | Theorems.hex_db.hex_54.Thm_CityPSS_kw_bit
-- name    : CityPSS.kw_bit
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.100606+00:00
-- url     : https://prove2.me/theorems/db54739e-faf6-59f9-b853-65413a16c2ab
-- title:
--   Katz–Wang one-bit FDH is tightly secure
-- statement:
--   Let $f$ be an automorphism of a finite commutative group $G$ and $M$ a finite message space. In the Katz–Wang one-bit scheme the secret key holds a uniformly random bit $b(m)$ for each message, the signature on $m$ is $(b(m),f^{-1}(H(b(m),m)))$, and $(\beta,\sigma)$ is valid on $m$ iff $f(\sigma)=H(\beta,m)$, where $H:\{0,1\}\times M\to G$ is a random oracle. For every forger $A$ with any number of hash and signing queries,
--   $$\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathrm{KW}}(A)\le 2\,\mathrm{Adv}^{\mathrm{ow}}_f(\mathrm{kwRed}(A)),$$
--   where $\mathrm{Adv}^{\mathrm{ow}}_f(I)=\Pr_{\omega,x}[I_\omega(f(x))=x]$ for uniform $x\in G$ and $\mathrm{kwRed}$ is the fixed reduction of the definition file: it guesses bits $c(m)$, programs $H(c(m),m)=f(s)$ and $H(\lnot c(m),m)=y\cdot f(s')$, answers signing queries with $(c(m),s)$ and outputs $\sigma^*\,s(\beta^*,m^*)^{-1}$.
-- source:
--   J. Katz, N. Wang, Efficiency improvements for signature schemes with tight security reductions, ACM CCS 2003, https://doi.org/10.1145/948109.948132, Theorem 2 (security of the claw-free-permutation scheme, $\varepsilon\le 2\varepsilon'$); the PRF bit is modelled as a uniformly random function

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS

/-- **Katz–Wang one-bit FDH is tightly secure (KW03).** For every automorphism `f` of a
finite commutative group, finite message space and forger `A` (any number of hash and
signing queries), the EUF-CMA advantage of `A` against the one-bit scheme
`σ = (b(m), f⁻¹(H(b(m), m)))` is at most twice the one-wayness advantage of the fixed
reduction `kwRed f A`. -/
theorem kw_bit {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type} [Fintype M]
    [DecidableEq M] (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G)) :
    advKW f A ≤ 2 * advOW f (kwRed f A) := by
  sorry

end CityPSS
