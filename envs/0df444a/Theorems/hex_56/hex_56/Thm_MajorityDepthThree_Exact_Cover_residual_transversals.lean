-- Prove2me | Theorems.hex_56.hex_56.Thm_MajorityDepthThree_Exact_Cover_residual_transversals
-- name    : MajorityDepthThree.Exact.Cover.residual_transversals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:17:52.721009+00:00
-- url     : https://prove2.me/theorems/56564bb1-7ea6-488f-9b0a-1635ed1ad56d
-- title:
--   Residual of a transversal family is the transversal family of the restricted formula
-- statement:
--   Let $F$ be a valid CNF on a finite set $V$ and let $\rho$ be a (generalised) restriction on $V$: disjoint sets $P,N\subseteq V$ of variables set to one and to zero, together with extra clauses on $V\setminus(P\cup N)$. The residual family of $\mathcal T(F)$ under $\rho$ (the sets $S\setminus P$ for transversals $S$ strongly consistent with $\rho$) equals the family of transversals of the restricted formula $F[\rho]$ on the ground set $V\setminus(P\cup N)$:
--
--   $$\mathcal T(F)_\rho=\mathcal T\big(F[\rho]\big).$$
--
--   Here $F[\rho]$ drops the clauses satisfied by $\rho$, deletes the fixed variables from the remaining clauses, and adds the extra clauses of $\rho$. This identifies the residual set systems of Section 5.1 with transversal families of smaller formulas, so the induction hypothesis applies to them.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.13, Definitions 5.4, 5.6 and Note 5.3

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem residual_transversals {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (ρ : Restriction V) :
    residual (transversals V F) ρ = transversals (V \ ρ.support) (restrictCNF F ρ) := by sorry

end MajorityDepthThree.Exact.Cover
