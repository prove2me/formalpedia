-- Prove2me | Theorems.hex_91.hex_9e.Thm_LeftoverQKD_remark_ordinary_two_universal
-- name    : LeftoverQKD.remark_ordinary_two_universal
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:02.033153+00:00
-- url     : https://prove2.me/theorems/919eefc4-e2a5-53d3-9b16-82fb521e9a14
-- title:
--   Remark (Ordinary 2-universality) — $\Delta(\rho,\mathcal H)\le\varepsilon^2+\tfrac12\sqrt{2(|\mathcal Z|-1)\kappa(\varepsilon)2^{-H^\varepsilon_{\min}(X|E)_\rho}}$
-- statement:
--   Let $\rho_{XE}$ be a finite-dimensional subnormalised classical–quantum state and $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho_{XE}}$. For an ordinary 2-universal hash family ($\Pr_S[h_S(x)=h_S(x')]\le1/|\mathcal Z|$ for $x\ne x'$, i.e. (A35) with $\mu=0$), (A43)
--   $$\Delta(\rho,\mathcal H)\le\varepsilon^2+\tfrac12\sqrt{2(|\mathcal Z|-1)\,\kappa(\varepsilon)\,2^{-H^\varepsilon_{\min}(X|E)_\rho}}.$$
--
--   Differences from the source:
--   - reading: the Remark states no hypotheses on $\rho$ and $\varepsilon$ → the standing hypotheses of Theorem 1 and Proposition 7: finite-dimensional subnormalised CQ $\rho_{XE}$ and $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho}$; reason: the Remark reuses the argument of Theorem 1 / Proposition 7 (pp. 19–21), whose hypotheses these are
--   - encoding: a finite-dimensional subnormalised CQ state $\rho_{XE}=\sum_x|x\rangle\langle x|\otimes\rho^x_E$ → its blocks `ρ : X → Matrix E E ℂ` (finite types), each positive semidefinite, with $\operatorname{Tr}\rho_{XE}\le1$; the operator is `cqOp ρ`; reason: the same objects; the smoothing in $H^\varepsilon_{\min}$ still ranges over all (not only CQ) subnormalised $\rho'_{XE}$, as in (A4)
--   - encoding: the real inequality with $\tfrac12\sqrt{\cdots 2^{-H^\varepsilon_{\min}(X|E)_\rho}}$ → the same inequality in $[0,\infty]$, with $2^{-H}$ computed by `twoPow` from the extended real $H^\varepsilon_{\min}$; reason: $H^\varepsilon_{\min}$ is extended-real valued in Lean; where it is finite (always, for $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho}$) the two inequalities coincide
--   - encoding: seed uniform on $\mathcal S$; output alphabet $\mathcal Z$ → average over a nonempty finite type `S`; `[Nonempty Z]`; reason: a uniform seed needs $\mathcal S\ne\emptyset$; $\mathcal Z=\emptyset$ forces $X=\emptyset$, $\rho=0$, where $\varepsilon<\sqrt{\operatorname{Tr}\rho}$ fails, so no instance is excluded
--   - reading: the Remark's two following sentences (Theorem 2 with the privacy-amplification term doubled; the key length at most one bit shorter) → only the displayed bound (A43); reason: the two sentences are informal consequences of (A43), not a separate mathematical claim; the mission plan drafts the displayed bound
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Remark (Ordinary 2-universality), p. 21

import Mathlib
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Remark (Ordinary 2-universality)** (arXiv:2609.38306v1, p. 21), under the standing hypotheses
of Proposition 7 on `ρ` and `ε`. For an ordinary 2-universal family
(`Pr_S[h_S(x) = h_S(x')] ≤ 1/|Z|` for `x ≠ x'`, i.e. (A35) with `μ = 0`):
`Δ(ρ, H) ≤ ε² + ½ √(2(|Z| − 1) κ(ε) 2^{−H^ε_min(X|E)_ρ})` (A43). -/
theorem remark_ordinary_two_universal {X Z S E : Type} [Fintype X] [DecidableEq X] [Fintype Z]
    [DecidableEq Z] [Nonempty Z] [Fintype S] [Nonempty S] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (cqOp ρ).trace.re) (h : S → X → Z)
    (hH : ∀ x x', x ≠ x' → collProb h x x' ≤ 1 / (Fintype.card Z : ℝ)) :
    ENNReal.ofReal (secrecy ρ h) ≤
      ENNReal.ofReal (ε ^ 2) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal (2 * ((Fintype.card Z : ℝ) - 1) * kappa ε) *
          twoPow (-smoothHmin ε (cqOp ρ))) ^ ((1 : ℝ) / 2) := by sorry

end LeftoverQKD
