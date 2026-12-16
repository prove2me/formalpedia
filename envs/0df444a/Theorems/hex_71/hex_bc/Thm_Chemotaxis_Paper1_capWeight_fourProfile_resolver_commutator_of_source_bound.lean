-- Prove2me | Theorems.hex_71.hex_bc.Thm_Chemotaxis_Paper1_capWeight_fourProfile_resolver_commutator_of_source_bound
-- name    : Chemotaxis.Paper1.capWeight_fourProfile_resolver_commutator_of_source_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:51:44.196032+00:00
-- url     : https://prove2.me/theorems/71bc9042-185e-5775-a7f9-20b4c78ececf
-- title:
--   Conditional weighted elliptic estimates for a four-profile source difference
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the real chemotaxis parameter tuple with flux exponent $m\ge1$, logistic exponent $\alpha\ge1$, elliptic source exponent $\gamma\ge1$, and sensitivity $\chi$. Let $M,\eta,R,B\in\mathbb R$ with $0\le\eta<1$. For each $i\in\{1,2\}$, let $u_i$ and $v_i$ be continuous bounded real functions on $\mathbb R$ taking values in $[0,M]$ at every point. For a profile $f$, write $\mathcal E_p[f]$ for its bounded whole-line elliptic response with source $f^\gamma$, so that $-\mathcal E_p[f]''+\mathcal E_p[f]=f^\gamma$. Set $S=(u_2^\gamma-u_1^\gamma)-(v_2^\gamma-v_1^\gamma)$ and $Z=(\mathcal E_p[u_2]-\mathcal E_p[u_1])-(\mathcal E_p[v_2]-\mathcal E_p[v_1])$. Thus $Z'$ is the corresponding difference of spatial derivatives. Use the weight $w(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$, where $x\in\mathbb R$, $\eta$ is the exponential rate, and $R$ is the cap location. The estimates are conditional on Lebesgue integrability of $w|S|^2$ and on $\int_{\mathbb R}w|S|^2\,dx\le B$, where $B$ is the source energy bound.
--
--   1. The weighted square $w|Z|^2$ is integrable.
--   2. The weighted square $w|Z'|^2$ is integrable.
--
--   The respective energy estimates are
--   $$
--   \int_{\mathbb R}w(x)|Z(x)|^2\,dx\le\frac{B}{(1-\eta)^2},\qquad
--   \int_{\mathbb R}w(x)|Z'(x)|^2\,dx\le\frac{B}{(1-\eta)^2}.
--   $$
--
--   The result transfers a weighted source energy bound to separate bounds for the elliptic response difference and its spatial derivative.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityFourProfileResolver.lean, lines 35-204, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_77.hex_dc.Def_Chemotaxis_Paper1_Theorem12TentWeightFiniteness
import Definitions.hex_63.hex_58.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFourProfileResolver
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem Chemotaxis.Paper1.capWeight_fourProfile_resolver_commutator_of_source_bound
    (p : CMParams) {M eta R B : ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    {u₂ u₁ v₂ v₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hv₂ : IsCUnifBdd v₂) (hv₁ : IsCUnifBdd v₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hv₂_mem : ∀ x, v₂ x ∈ Set.Icc (0 : ℝ) M)
    (hv₁_mem : ∀ x, v₁ x ∈ Set.Icc (0 : ℝ) M)
    (hsource : Integrable (fun x => capWeight eta R x *
      |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2))
    (hsourceBound :
      (∫ x : ℝ, capWeight eta R x *
        |fourProfilePowerSource p u₂ u₁ v₂ v₁ x| ^ 2) ≤ B) :
    (Integrable (fun x => capWeight eta R x *
        |fourProfileResolverValue p u₂ u₁ v₂ v₁ x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |fourProfileResolverValue p u₂ u₁ v₂ v₁ x| ^ 2) ≤
          (1 / (1 - eta)) ^ 2 * B) ∧
    (Integrable (fun x => capWeight eta R x *
        |fourProfileResolverGradient p u₂ u₁ v₂ v₁ x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |fourProfileResolverGradient p u₂ u₁ v₂ v₁ x| ^ 2) ≤
          (1 / (1 - eta)) ^ 2 * B) := by sorry
