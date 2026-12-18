-- Prove2me | Theorems.hex_bc.hex_3a.Thm_LeftoverQKD_remark_constant_collision
-- name    : LeftoverQKD.remark_constant_collision
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:52.359673+00:00
-- url     : https://prove2.me/theorems/bc3a5671-d8cc-5401-874f-5a1c4988abc4
-- title:
--   Remark (Constant collision probability) — $\Delta(\rho,\mathcal H)\le\varepsilon^2+\tfrac12\sqrt{|\mathcal Z|(1-c)\kappa(\varepsilon)2^{-H^\varepsilon_{\min}(X|E)_\rho}}$
-- statement:
--   Let $\rho_{XE}$ be a finite-dimensional subnormalised classical–quantum state and $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho_{XE}}$. If the hash family satisfies $\Pr_S[h_S(x)=h_S(x')]=c\le1/|\mathcal Z|$ for every $x\ne x'$, then (A44)
--   $$\Delta(\rho,\mathcal H)\le\varepsilon^2+\tfrac12\sqrt{|\mathcal Z|(1-c)\,\kappa(\varepsilon)\,2^{-H^\varepsilon_{\min}(X|E)_\rho}}.$$
--
--   Differences from the source:
--   - reading: the Remark states no hypotheses on $\rho$ and $\varepsilon$ → the standing hypotheses of Theorem 1 and Proposition 7: finite-dimensional subnormalised CQ $\rho_{XE}$ and $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho}$; reason: the Remark reuses the argument of Theorem 1 / Proposition 7 (pp. 19–21), whose hypotheses these are
--   - encoding: a finite-dimensional subnormalised CQ state $\rho_{XE}=\sum_x|x\rangle\langle x|\otimes\rho^x_E$ → its blocks `ρ : X → Matrix E E ℂ` (finite types), each positive semidefinite, with $\operatorname{Tr}\rho_{XE}\le1$; the operator is `cqOp ρ`; reason: the same objects; the smoothing in $H^\varepsilon_{\min}$ still ranges over all (not only CQ) subnormalised $\rho'_{XE}$, as in (A4)
--   - encoding: the real inequality with $\tfrac12\sqrt{\cdots 2^{-H^\varepsilon_{\min}(X|E)_\rho}}$ → the same inequality in $[0,\infty]$, with $2^{-H}$ computed by `twoPow` from the extended real $H^\varepsilon_{\min}$; reason: $H^\varepsilon_{\min}$ is extended-real valued in Lean; where it is finite (always, for $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho}$) the two inequalities coincide
--   - encoding: seed uniform on $\mathcal S$; output alphabet $\mathcal Z$ → average over a nonempty finite type `S`; `[Nonempty Z]`; reason: a uniform seed needs $\mathcal S\ne\emptyset$; $\mathcal Z=\emptyset$ forces $X=\emptyset$, $\rho=0$, where $\varepsilon<\sqrt{\operatorname{Tr}\rho}$ fails, so no instance is excluded
--   - reading: 'In particular, $c=1/|\mathcal Z|$ recovers Theorem 1' → not a separate clause; reason: it is the arithmetic identity $|\mathcal Z|(1-1/|\mathcal Z|)=|\mathcal Z|-1$ applied to (A44), whose bound for $c=1/|\mathcal Z|$ is clause 1 of Theorem 1
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Remark (Constant collision probability), p. 21

import Mathlib
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Remark (Constant collision probability)** (arXiv:2609.38306v1, p. 21), under the standing
hypotheses of Theorem 1 on `ρ` and `ε`. If `Pr_S[h_S(x) = h_S(x')] = c ≤ 1/|Z|` for every `x ≠ x'`,
then `Δ(ρ, H) ≤ ε² + ½ √(|Z| (1 − c) κ(ε) 2^{−H^ε_min(X|E)_ρ})` (A44). -/
theorem remark_constant_collision {X Z S E : Type} [Fintype X] [DecidableEq X] [Fintype Z]
    [DecidableEq Z] [Nonempty Z] [Fintype S] [Nonempty S] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (cqOp ρ).trace.re) (h : S → X → Z) (c : ℝ)
    (hc : c ≤ 1 / (Fintype.card Z : ℝ)) (hcoll : ∀ x x', x ≠ x' → collProb h x x' = c) :
    ENNReal.ofReal (secrecy ρ h) ≤
      ENNReal.ofReal (ε ^ 2) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal ((Fintype.card Z : ℝ) * (1 - c) * kappa ε) *
          twoPow (-smoothHmin ε (cqOp ρ))) ^ ((1 : ℝ) / 2) := by sorry

end LeftoverQKD
