-- Prove2me | Theorems.hex_c5.hex_bc.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiNonpos_scaled
-- name    : Chemotaxis.Paper1.wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiNonpos_scaled
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:18.902051+00:00
-- url     : https://prove2.me/theorems/c5bce816-ebcf-5964-b605-ed1c04674af0
-- title:
--   Conditional persistence of a lower plateau after restart for nonpositive sensitivity
-- statement:
--   Let $m\geq1$, $\gamma\geq1$, and $\alpha\geq1$ be the real chemotactic mobility, elliptic source, and logistic exponents. Assume that the real chemotactic sensitivity satisfies $\chi\leq0$ and that $\alpha\leq m+\gamma-1$. Let $U$ be the global whole-line Cauchy population from a bounded, uniformly continuous, nonnegative initial population $u_0$ on $\mathbb R$. Take a restart time $t_0>0$ and a duration $T>0$. Choose real decay rates $\kappa$ and $\widetilde\kappa$ and frame speed $c$ with $0<\kappa<1$, $\kappa<\widetilde\kappa\leq\min\{(1+\alpha)\kappa,\,m\kappa+1/2,\,1\}$, and $c=\kappa+\kappa^{-1}$. The auxiliary scale in the lower-barrier conditions is fixed at $1$. Take a real upper-envelope scale $Q\geq1$ and a real lower-barrier coefficient $D\geq1$. Require $D>(1+|\chi|K)/S$, where $K$ is the scaled lower-barrier estimate coefficient determined by $m$, $\gamma$, $\alpha$, $\chi$, $Q$, $\kappa$, and $\widetilde\kappa$, and $S$ is the speed denominator determined by $c$ and $\widetilde\kappa$.
--
--   Let $B$ be the lower plateau profile with parameters $\kappa$, $\widetilde\kappa$, and $D$. It agrees with the underlying lower profile to the right of its joining point and equals the value of that profile at the joining point everywhere to its left, including the joining point itself. Assume that for every $x\in\mathbb R$, $B(x)$ is no greater than $\min\{(1+|\chi|)^{-1},\,(\kappa/(\widetilde\kappa D))^{\kappa/(\widetilde\kappa-\kappa)}(1-\kappa/\widetilde\kappa)\}$. Let $A$ denote the scaled upper barrier with decay rate $\kappa$ and scale $Q$. For every elapsed time $t\in[0,T]$, assume that the restarted profile $V(t,x)=U(t_0+t,x+c(t_0+t))$ is bounded and uniformly continuous in the moving spatial coordinate $x$ and satisfies $0\leq V(t,x)\leq A(x)$ for every $x\in\mathbb R$. Assume also that $B(x)\leq V(0,x)$ for every $x\in\mathbb R$. Conditional on these hypotheses, for every $t\in[0,T]$ and every $x\in\mathbb R$ one has
--   $$
--   B(x)\leq U(t_0+t,x+c(t_0+t)).
--   $$
--   The explicit formulas for the underlying lower profile, its joining point, the scaled upper barrier, and the quantities $K$ and $S$ are not supplied.
--
--   The result propagates the initial lower comparison throughout the prescribed finite trapping interval on the whole line. The upper trapping bound is a hypothesis, not a conclusion.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiNegPlateauWindowComparisonNatural.lean, lines 25-319, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_14.hex_a0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityScaledPlateauOperatorNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiNonpos_scaled
    (p : CMParams) (hchi : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {c t₀ T kappa kappaTilde D Q : ℝ}
    (ht₀ : 0 < t₀) (hT : 0 < T)
    (hcond : PaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      constantSubsolutionThreshold p.χ kappa kappaTilde D)
    (htrap : InTimeWaveTrapSet kappa Q T (fun t x =>
      wholeLineCauchyGlobalU p u₀ (t₀ + t)
        (x + c * (t₀ + t))))
    (hinit : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      wholeLineCauchyGlobalU p u₀ t₀ (x + c * t₀)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      lowerBarrierPlateau kappa kappaTilde D x ≤
        wholeLineCauchyGlobalU p u₀ (t₀ + t)
          (x + c * (t₀ + t)) := by sorry
