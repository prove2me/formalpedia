-- Prove2me | Theorems.hex_ce.hex_1c.Thm_Chemotaxis_Paper1_exists_eventual_chiPos_halfLine_ceiling
-- name    : Chemotaxis.Paper1.exists_eventual_chiPos_halfLine_ceiling
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:06.905259+00:00
-- url     : https://prove2.me/theorems/ce1c1839-cd68-5934-a569-86476fbbafb5
-- title:
--   Conditional eventual ceiling on a moving left half-line
-- statement:
--   Consider the parabolic–elliptic chemotaxis Cauchy problem on $\mathbb R$, with no spatial boundary. Let $\chi$ be the chemotactic sensitivity and let $m$, $\gamma$, and $\alpha$ be the exponents in the chemotactic flux, the elliptic source, and the logistic damping, respectively. Assume $m,\gamma,\alpha\ge 1$, $0<\chi<1$, and $\alpha=m+\gamma-1$. The whole-line ceiling regime requires either $\chi\le 0$, or $\chi\ge 0$ together with either $\alpha>m+\gamma-1$ or both $\chi<1$ and $\alpha=m+\gamma-1$. The stated critical assumptions satisfy the last alternative.
--
--   Let $u_0$ be bounded and uniformly continuous on $\mathbb R$, with $u_0(x)\ge 0$ for every $x\in\mathbb R$. Assume that there exist $\eta>0$ and $X\in\mathbb R$ such that $u_0(x)\ge\eta$ for every $x\le X$. Write $u(t,x)$ for the global whole-line Cauchy solution with datum $u_0$, where $t\ge 0$ is time and $x$ is the laboratory coordinate. For a real speed $c$, write $w(t,z)=u(t,z+ct)$ for the density at the moving coordinate $z\in\mathbb R$.
--
--   For a positive upper reference level $B$ and a positive test level $y$, write $F(B,y)=1-y^\alpha-\chi y^{m-1}(B^\gamma-y^\gamma)$ for the lower comparison margin. For a positive lower reference level $a$ and a positive test level $y$, write $Q(a,y)=y^\alpha-1-\chi y^{m-1}(y^\gamma-a^\gamma)$ for the upper comparison margin. Assume existing bounds $0<\ell<1<M$ with $F(M,\ell)>0$ and $Q(\ell,M)>0$. Let $s$ be their starting time and $b_0$ their moving cutoff, both real. For every $t\ge s$ and every $z\le b_0$, assume $\ell\le w(t,z)\le M$. Let $G$ be a real whole-line ceiling with $M\le G$ and assume that for every $t\ge 0$ and every $x\in\mathbb R$, $u(t,x)\le G$.
--
--   For a real tolerance $\delta$, assume finite-time target levels $L$ and $A$ and intermediate comparison levels $L_*$ and $A_*$ with $\ell<L<L_*<1<A_*<A<M$. Assume $F(M,L_*)>0$, $Q(L,A_*)>0$, $0<F(M,L)\le\delta/2$, $0<Q(L,A)\le\delta/2$, and $F(A,L)>0$. Assume also that both comparison rates without the buffer correction are strictly positive. The lower rate uses the existing upper and lower levels $M$ and $\ell$ and the intermediate target $L_*$. The upper rate uses the new lower level $L$, the intermediate target $A_*$, and the existing upper level $M$.
--
--   Let $b$ be the new moving cutoff and $R\ge 0$ the buffer width, with $b+R\le b_0$. Assume that for every $t\ge T_b$ and every $z\in[b,b+R]$, one has $L_*<w(t,z)<A_*$, where $T_b\in\mathbb R$ is the starting time of the buffer bounds. Let $t_1>0$ satisfy $s\le t_1$ and $T_b\le t_1$. Assume that for every $t\ge t_1$ and every $z\le b$, one has $L\le w(t,z)$. Finally, require the exponential tail contribution $\chi M^{m-1}(e^{-R}/2)L^\gamma$ to be strictly smaller than $Q(L,A_*)$.
--
--   Under these additional assumptions, the conditional conclusion is
--   $$
--   \exists t_2\in\mathbb R\quad t_2\ge t_1\quad\text{and}\quad \forall t\ge t_2\ \forall z\le b\quad L\le u(t,z+ct)\le A.
--   $$
--
--   The result supplies the upper-bound step in a buffered refinement of the moving half-line bounds. It retains the assumed lower bound $L$ and gives the improved ceiling $A<M$ uniformly on $z\le b$ from a single time $t_2$ onward. The cutoff $b$ restricts the region of the estimate and is not a spatial boundary of the Cauchy problem.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosHalfLineSuccessor.lean, lines 517-649, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_b9.hex_6c.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineRectangle
import Definitions.hex_1b.hex_cb.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineTargets
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.exists_eventual_chiPos_halfLine_ceiling
    (p : CMParams) (hchi : 0 < p.χ) (hchi_lt : p.χ < 1)
    (hcritical : p.α = p.m + p.γ - 1)
    (hceiling : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1) (c : ℝ)
    {G delta R cut Tbuf t₁ : ℝ}
    (old : ChiPosHalfLineRectangle p c
      (wholeLineCauchyGlobalU p u₀))
    (hMG : old.M ≤ G)
    (hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G)
    (hR : 0 ≤ R) (hcutR_old : cut + R ≤ old.cut)
    (targets : ChiPosHalfLineRoundTargets p old.ell old.M delta)
    (hbuffer : ∀ t, Tbuf ≤ t → ∀ z ∈ Set.Icc cut (cut + R),
      coMovingPath c (wholeLineCauchyGlobalU p u₀) t z ∈
        Set.Ioo targets.Lraw targets.Araw)
    (ht₁ : 0 < t₁) (hold_t₁ : old.start ≤ t₁) (hTbuf_t₁ : Tbuf ≤ t₁)
    (hfloor : ∀ t, t₁ ≤ t → ∀ z, z ≤ cut →
      targets.L ≤ coMovingPath c (wholeLineCauchyGlobalU p u₀) t z)
    (htail : p.χ * old.M ^ (p.m - 1) *
        (Real.exp (-R) / 2) * targets.L ^ p.γ <
      chiPosCeilingGap p targets.L targets.Araw) :
    ∃ t₂ : ℝ, t₁ ≤ t₂ ∧
      ∀ t, t₂ ≤ t → ∀ z, z ≤ cut →
        coMovingPath c (wholeLineCauchyGlobalU p u₀) t z ∈
          Set.Icc targets.L targets.A := by sorry
