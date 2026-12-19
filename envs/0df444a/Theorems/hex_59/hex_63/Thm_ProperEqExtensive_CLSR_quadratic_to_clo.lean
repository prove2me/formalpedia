-- Prove2me | Theorems.hex_59.hex_63.Thm_ProperEqExtensive_CLSR_quadratic_to_clo
-- name    : ProperEqExtensive.CLSR.quadratic_to_clo
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:30.412529+00:00
-- url     : https://prove2.me/theorems/5963cf47-f889-5f92-9ae4-be6c28fa3953
-- title:
--   Box-QP KKT reduces to piecewise linear Continuous-LocalOpt
-- statement:
--   KKT points of box-constrained quadratic programs reduce to Continuous-LocalOpt with piecewise linear circuits.
--
--   An instance of the quadratic KKT problem is a symmetric rational matrix $Q\in\mathbb Q^{m\times m}$ and a vector $c\in\mathbb Q^m$ ($m\ge1$). A solution is a rational point $z\in[0,1]^m$ satisfying the exact KKT conditions of
--
--   $$
--   \min_{z\in[0,1]^m}\ \tfrac12 z^{\top}Qz+c^{\top}z .
--   $$
--
--   That is, for every $i$, $z_i>0\Rightarrow (Qz+c)_i\le0$ and $z_i<1\Rightarrow (Qz+c)_i\ge0$.
--
--   The theorem states that this problem polynomial-time reduces to Continuous-LocalOpt as defined in the paper. There, an instance consists of rationals $\varepsilon,L>0$ and piecewise linear arithmetic circuits $p:[0,1]^n\to[0,1]$ and $g:[0,1]^n\to[0,1]^n$. A solution is a rational $x\in[0,1]^n$ with $p(g(x))\ge p(x)-\varepsilon$, or a pair of rational points witnessing that $p$ or $g$ is not $L$-Lipschitz.
--
--   This is the membership of the CLS-complete quadratic KKT problem (Fearnley–Goldberg–Hollender–Savani) in CLS as defined with piecewise linear circuits (Daskalakis–Papadimitriou 2011). The intended proof takes $g$ to be a projected gradient step and $p$ a piecewise linear approximation of the objective. An approximate local optimum is then an approximate KKT point, which is rounded to an exact one.
--
--   **Formalization Note** The quadratic KKT problem is `NetworkEquilibriumCLS.LinearNash.quadraticSearch`. The target problem has every string valid and answer set `contLocalOptProblem c`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs (STOC 2024), membership of QP-KKT in CLS; Daskalakis and Papadimitriou 2011 (Continuous-LocalOpt); arXiv:2602.10096v1 Theorem 5.7(4)

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

namespace ProperEqExtensive.CLSR

theorem quadratic_to_clo :
    CardinalMatching.SearchReduces NetworkEquilibriumCLS.LinearNash.quadraticSearch
      ⟨fun _ => True, fun c y => y ∈ ProperEqExtensive.contLocalOptProblem c⟩ := by
  sorry

end ProperEqExtensive.CLSR
