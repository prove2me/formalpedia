-- Prove2me | Theorems.hex_80.hex_cd.Thm_CityPSS_pfdh_cor
-- name    : CityPSS.pfdh_cor
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.170753+00:00
-- url     : https://prove2.me/theorems/80cd2336-3e2b-50a2-82a0-f54c4a5f359c
-- title:
--   PFDH loses at most $e^2(1+q_S/|R_s|)$
-- statement:
--   In the PFDH setting of `pfdh_tight`, instantiate the reduction with list length $t=|R_s|-1$ and bias $1/N$ for $N=\lfloor q_S/|R_s|\rfloor+1$. Then every forger $A$ with at most $q_S$ signing queries satisfies
--   $$\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathrm{PFDH}}(A)\le e^2\Big(1+\frac{q_S}{|R_s|}\Big)\,\mathrm{Adv}^{\mathrm{ow}}_f\big(\mathrm{pfdhRed}(q_S,\,|R_s|-1,\,\lfloor q_S/|R_s|\rfloor+1,\,A)\big).$$
--   Here $q_S/|R_s|$ in the factor is real division and $\lfloor q_S/|R_s|\rfloor$ in the reduction's parameter is integer division.
-- source:
--   Corollary of pfdh_tight; matches the $O(1+q_S/2^{k_0})$ loss of J.-S. Coron, Optimal security proofs for PSS and other signature schemes, EUROCRYPT 2002, https://eprint.iacr.org/2001/062, Section 3, with constant $e^2$ (Coron's constant $1+6q_S/2^{k_0}$ unverified)

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS

/-- **PFDH loses at most `e² (1 + qS / |Rs|)` (Coron-style corollary).** Instantiating
`pfdhRed` with list length `t = |Rs| - 1` and bias `1 / N`, `N = ⌊qS / |Rs|⌋ + 1`, the
EUF-CMA advantage of every PFDH forger with at most `qS` signing queries satisfies
```
Adv^{euf-cma}_{PFDH}(A) ≤ e² · (1 + qS / |Rs|) · Adv^{ow}_f(pfdhRed f qS (|Rs| - 1) N A).
```
-/
theorem pfdh_cor {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs : Type}
    [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
    (f : G ≃* G) (qS : ℕ) (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) :
    advPFDH f qS A ≤ Real.exp 2 * (1 + (qS : ℝ) / Fintype.card Rs) *
      advOW f (pfdhRed f qS (Fintype.card Rs - 1) (qS / Fintype.card Rs + 1) A) := by
  sorry

end CityPSS
