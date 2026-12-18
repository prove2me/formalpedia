-- Prove2me | Theorems.hex_d1.hex_ef.Thm_LeftoverQKD_proposition_7
-- name    : LeftoverQKD.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:01.17874+00:00
-- url     : https://prove2.me/theorems/d1effde0-a83d-5276-8219-7b7396f5cc74
-- title:
--   Proposition 7 — almost 2-universal hashing: $\Delta\le\varepsilon^2+\tfrac12\sqrt{2[|\mathcal Z|-1+\mu(|\mathcal X|-1)]\,\kappa(\varepsilon)2^{-H^\varepsilon_{\min}}}$
-- statement:
--   Let $\rho_{XE}$ be a finite-dimensional subnormalised classical–quantum state and $\varepsilon\in[0,\sqrt{\operatorname{Tr}\rho_{XE}})$. Let $\mu\ge0$ and let the hash family satisfy (A35): $\Pr_S[h_S(x)=h_S(x')]\le(1+\mu)/|\mathcal Z|$ for $x\ne x'$. Then (A36)
--   $$\Delta(\rho,\mathcal H)\le\varepsilon^2+\tfrac12\sqrt{2\big[|\mathcal Z|-1+\mu(|\mathcal X|-1)\big]\,2^{\inf_{\sigma_E\in\mathcal S(E)}D^{\varepsilon^2,\mathbb M}_2(\rho_{XE}\|I_X\otimes\sigma_E)}}\le\varepsilon^2+\tfrac12\sqrt{2\big[|\mathcal Z|-1+\mu(|\mathcal X|-1)\big]\,\kappa(\varepsilon)\,2^{-H^\varepsilon_{\min}(X|E)_\rho}},$$
--   with $\kappa$ as in (A11).
--
--   Differences from the source:
--   - encoding: a finite-dimensional subnormalised CQ state $\rho_{XE}=\sum_x|x\rangle\langle x|\otimes\rho^x_E$ → its blocks `ρ : X → Matrix E E ℂ` (finite types), each positive semidefinite, with $\operatorname{Tr}\rho_{XE}\le1$; the operator is `cqOp ρ`; reason: the same objects; the smoothing in $H^\varepsilon_{\min}$ still ranges over all (not only CQ) subnormalised $\rho'_{XE}$, as in (A4)
--   - encoding: the real chain (A36) with $2^{\inf D}$ and $2^{-H^\varepsilon_{\min}}$ → the two inequalities in $[0,\infty]$, with $2^{x}$ of the extended reals $\inf D$ and $-H$ computed by `twoPow`; reason: the divergence and the entropy are extended-real valued in Lean; where they are finite the inequalities coincide
--   - encoding: seed uniform on $\mathcal S$; output alphabet $\mathcal Z$ → average over a nonempty finite type `S`; `[Nonempty Z]`; reason: a uniform seed needs $\mathcal S\ne\emptyset$; $\mathcal Z=\emptyset$ forces $X=\emptyset$, $\rho=0$, where $\varepsilon<\sqrt{\operatorname{Tr}\rho}$ fails, so no instance is excluded
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Proposition 7, p. 20

import Mathlib
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Proposition 7** (Almost 2-universal hashing; arXiv:2609.38306v1, p. 20). Let `ρ_XE` be a
finite-dimensional subnormalised classical–quantum state and `ε ∈ [0, √Tr ρ_XE)`. For `μ ≥ 0` and
every hash family with `Pr_S[h_S(x) = h_S(x')] ≤ (1 + μ)/|Z|` for `x ≠ x'` (A35):

`Δ(ρ, H) ≤ ε² + ½ √(2[|Z| − 1 + μ(|X| − 1)] 2^{inf_{σ_E ∈ S(E)} D^{ε²,M}_2(ρ_XE ‖ I_X ⊗ σ_E)})`
`        ≤ ε² + ½ √(2[|Z| − 1 + μ(|X| − 1)] κ(ε) 2^{−H^ε_min(X|E)_ρ})` (A36),

computed in `ℝ≥0∞` (`2^{·}` of an extended real via `twoPow`). -/
theorem proposition_7 {X Z S E : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] [Fintype S] [Nonempty S] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (cqOp ρ).trace.re) (μ : ℝ) (hμ : 0 ≤ μ) (h : S → X → Z)
    (hH : IsAlmostTwoUniversal μ h) :
    ENNReal.ofReal (secrecy ρ h) ≤
      ENNReal.ofReal (ε ^ 2) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal (2 * ((Fintype.card Z : ℝ) - 1 + μ * ((Fintype.card X : ℝ) - 1))) *
          twoPow (⨅ (σE : Matrix E E ℂ) (_ : IsState σE),
            measCollDiv (ε ^ 2) (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σE))) ^ ((1 : ℝ) / 2) ∧
    ENNReal.ofReal (ε ^ 2) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal (2 * ((Fintype.card Z : ℝ) - 1 + μ * ((Fintype.card X : ℝ) - 1))) *
          twoPow (⨅ (σE : Matrix E E ℂ) (_ : IsState σE),
            measCollDiv (ε ^ 2) (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σE))) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (ε ^ 2) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal (2 * ((Fintype.card Z : ℝ) - 1 + μ * ((Fintype.card X : ℝ) - 1)) *
            kappa ε) *
          twoPow (-smoothHmin ε (cqOp ρ))) ^ ((1 : ℝ) / 2) := by sorry

end LeftoverQKD
