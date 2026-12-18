-- Prove2me | Theorems.hex_62.hex_62.Thm_ProperEqExtensive_PPADRed_circ_math
-- name    : ProperEqExtensive.PPADRed.circ_math
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:26:50.363846+00:00
-- url     : https://prove2.me/theorems/62622d79-37da-5dc6-9ff6-21c352e2dd6b
-- title:
--   PPAD circuit: fixed points are $\hat\varepsilon$-sequentially proper equilibria
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form with $n$ players, sequence sets $\Sigma_i$ of sizes $m_i$, and total dimension $d=\sum_i m_i$. Let $C_\Gamma$ be the PPAD circuit `gen` of the definition ProperEqExtensive_PPADRed_Circ, and let $\hat\varepsilon=\hat\varepsilon(\Gamma)=2^{-(|\langle\Gamma\rangle|+10)^6}$. If $\Gamma$ is a polymatrix game, then:
--
--   1. $C_\Gamma$ is a well-formed circuit with $N=1+d$ inputs and $N$ outputs;
--   2. $C_\Gamma$ is piecewise linear: every multiplication is by a rational constant;
--   3. $C_\Gamma$ maps $[0,1]^N$ into $[0,1]^N$;
--   4. every fixed point $z\in[0,1]^N$ of $C_\Gamma$ encodes, in coordinates $1+\mathrm{off}_i+\sigma$, a profile $x$ such that, for every player $i$,
--   $$x_i\in X_i,\qquad x_i[\sigma]\ge(\hat\varepsilon/2)^{m_i}\ \ \forall\sigma,\qquad u_i^*(\sigma)<u_i^*(\sigma')\ \Rightarrow\ x_i[\sigma]\le\hat\varepsilon\,x_i[\sigma'],$$
--   where $u_i^*$ is computed from player $i$'s utility vector $u_i(\cdot,x_{-i})$. In other words, $x$ is an $\hat\varepsilon$-sequentially proper equilibrium in the convention of LP (4).
--
--   This is the mathematical half of the PPAD membership in Theorem 5.7. The other half, CircPoly, says that $\langle\Gamma\rangle\mapsto\langle C_\Gamma\rangle$ is polynomial-time computable.
-- source:
--   arXiv:2602.10096v1, Section 5, Theorem 5.7 (PPAD membership of polymatrix games), LP (4) p. 10

import Mathlib
import Definitions.hex_ff.hex_2d.Def_ProperEqExtensive_PPADRed_Circ

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

theorem circ_math (Γ : EFG) (hΓ : Γ.IsPolymatrix) :
    (gen Γ).HasShape (1 + Γ.dim) (1 + Γ.dim) ∧ (gen Γ).IsPL ∧
      (gen Γ).MapsCube (1 + Γ.dim) (1 + Γ.dim) ∧
      ∀ z : Fin (1 + Γ.dim) → ℝ, z ∈ cube (1 + Γ.dim) → (gen Γ).toFun (1 + Γ.dim) z = z →
        Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend z)) := by sorry

end ProperEqExtensive.PPADRed
