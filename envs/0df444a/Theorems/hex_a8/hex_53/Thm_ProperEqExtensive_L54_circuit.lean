-- Prove2me | Theorems.hex_a8.hex_53.Thm_ProperEqExtensive_L54_circuit
-- name    : ProperEqExtensive.L54.circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:34:50.450204+00:00
-- url     : https://prove2.me/theorems/a8538060-c307-59bf-96c7-24e7e6c03ce1
-- title:
--   Lemma 5.4 (construction): a polynomial-time fixed-point circuit for ε-sequentially proper equilibria
-- statement:
--   There is a polynomial-time algorithm that maps every extensive-form game $\Gamma$ (total sequence-form dimension $d = \sum_i d_i$) to an arithmetic circuit $F : [0,1] \times Q \to Q$ with $Q = [0,1]^d \times [0,1]^t$ (gates $+, -, \times, \max, \min$ and rational constants; input $0$ is $\varepsilon$, followed by $x$ and the auxiliary $\alpha$) such that:
--
--   1. $F$ maps the cube into the cube;
--   2. for every $\varepsilon \in (0,1]$, every fixed point $F(\varepsilon, x, \alpha) = (x, \alpha)$ has $x$ an $\varepsilon$-sequentially proper equilibrium in the LP (4) convention (coordinates at least $(\varepsilon/2)^{d_i}$);
--   3. if $\Gamma$ is polymatrix, $F$ is piecewise linear when $\varepsilon$ is treated as a constant.
--
--   This is the circuit-construction part of Lemma 5.4, without the final limit statement.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.4 and its proof, p. 14 (PDF p. 16), using Theorem 5.2 (CLF gates, Filos-Ratsikas et al. 2021)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L54

open ProperEqExtensive

theorem circuit :
    ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ Γ : EFG, ∃ (F : Circuit) (t : ℕ), A Γ.enc = encCircuit F ∧
        F.HasShape (1 + Γ.dim + t) (Γ.dim + t) ∧
        F.MapsCube (1 + Γ.dim + t) (Γ.dim + t) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ v : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + Γ.dim + t → v k ∈ Set.Icc (0 : ℝ) 1) →
          (∀ o, o < Γ.dim + t → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
          Γ.IsEpsSeqProperEqFloor ε (Γ.unflat v)) ∧
        (Γ.IsPolymatrix → F.IsPLInParam 0) := by sorry

end ProperEqExtensive.L54
