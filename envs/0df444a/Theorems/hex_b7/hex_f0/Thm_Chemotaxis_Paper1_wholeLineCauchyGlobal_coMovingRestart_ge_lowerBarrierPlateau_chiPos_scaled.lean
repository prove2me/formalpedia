-- Prove2me | Theorems.hex_b7.hex_f0.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiPos_scaled
-- name    : Chemotaxis.Paper1.wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiPos_scaled
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:18.690358+00:00
-- url     : https://prove2.me/theorems/b7f0532d-c5e6-5793-aca6-642ae539e672
-- title:
--   Conditional persistence of a lower plateau after restart for small nonnegative sensitivity
-- statement:
--   Let $m\geq1$, $\gamma\geq1$, and $\alpha\geq1$ be the real chemotactic mobility, elliptic source, and logistic exponents, and let $\chi$ be the real chemotactic sensitivity. Assume the whole-line parameter regime in which either $\chi\leq0$, or $\chi\geq0$ and one has either $m+\gamma-1<\alpha$ or both $\chi<1$ and $\alpha=m+\gamma-1$. In addition, impose $\alpha=m+\gamma-1$ and $0\leq\chi<\min\{1/2,\chi_\ast\}$, where $\chi_\ast$ is the parameter-dependent sensitivity threshold. Let $U$ be the global whole-line Cauchy population from a bounded, uniformly continuous, nonnegative initial population $u_0$ on $\mathbb R$. Take a restart time $t_0>0$ and a duration $T>0$. Choose real decay rates $\kappa$ and $\widetilde\kappa$ and frame speed $c$ with $0<\kappa<1$, $\kappa<\widetilde\kappa\leq\min\{(1+\alpha)\kappa,\,m\kappa+1/2,\,1\}$, and $c=\kappa+\kappa^{-1}$. The auxiliary scale in the lower-barrier conditions is fixed at $1$. Take a real upper-envelope scale $Q\geq1$ with $\chi Q^\gamma<1$, and a real lower-barrier coefficient $D\geq1$. Require $D>(1+|\chi|K)/S$, where $K$ is the scaled lower-barrier estimate coefficient determined by $m$, $\gamma$, $\alpha$, $\chi$, $Q$, $\kappa$, and $\widetilde\kappa$, and $S$ is the speed denominator determined by $c$ and $\widetilde\kappa$.
--
--   Let $B$ be the lower plateau profile with parameters $\kappa$, $\widetilde\kappa$, and $D$. It agrees with the underlying lower profile to the right of its joining point and equals the value of that profile at the joining point everywhere to its left, including the joining point itself. Assume that $B(x)\leq\min\{1,(1-\chi Q^\gamma)/(2(1-\chi))\}$ for every $x\in\mathbb R$. Let $A$ denote the scaled upper barrier with decay rate $\kappa$ and scale $Q$. For every elapsed time $t\in[0,T]$, assume that the restarted profile $V(t,x)=U(t_0+t,x+c(t_0+t))$ is bounded and uniformly continuous in the moving spatial coordinate $x$ and satisfies $0\leq V(t,x)\leq A(x)$ for every $x\in\mathbb R$. Assume also that $B(x)\leq V(0,x)$ for every $x\in\mathbb R$. Conditional on these hypotheses, for every $t\in[0,T]$ and every $x\in\mathbb R$ one has
--   $$
--   B(x)\leq U(t_0+t,x+c(t_0+t)).
--   $$
--   The explicit formulas for the underlying lower profile, its joining point, the scaled upper barrier, and the quantities $K$, $S$, and $\chi_\ast$ are not supplied.
--
--   The result propagates the initial lower comparison on the whole line throughout the finite interval on which the scaled upper trapping bound is assumed. The sensitivity restriction and the scale-dependent plateau height are hypotheses for this comparison.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosPlateauPersistence.lean, lines 455-741, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_aa.hex_93.Def_Chemotaxis_Paper1_WholeLineChiPosPlateauPersistence
import Definitions.hex_14.hex_a0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityScaledPlateauOperatorNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiPos_scaled
    (p : CMParams) (hceiling : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {c t₀ T kappa kappaTilde D Q : ℝ}
    (ht₀ : 0 < t₀) (hT : 0 < T)
    (hcond : PositivePaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q) (hQχ : p.χ * Q ^ p.γ < 1)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      chiPosTrapPlateauFloor p Q)
    (htrap : InTimeWaveTrapSet kappa Q T (fun t x =>
      wholeLineCauchyGlobalU p u₀ (t₀ + t)
        (x + c * (t₀ + t))))
    (hinit : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      wholeLineCauchyGlobalU p u₀ t₀ (x + c * t₀)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      lowerBarrierPlateau kappa kappaTilde D x ≤
        wholeLineCauchyGlobalU p u₀ (t₀ + t)
          (x + c * (t₀ + t)) := by sorry
