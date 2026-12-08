-- Prove2me | Theorems.hex_58.hex_bf.Thm_UnifiedStrongConverse_lemma_6
-- name    : UnifiedStrongConverse.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:24.68462+00:00
-- url     : https://prove2.me/theorems/58bf9b1c-f4d9-5fc4-bd68-ef56c1d9ebf8
-- title:
--   Lemma 6 (corrected: $\mathrm{Tr}\,\rho\le1$) — Chebyshev-type bound on $\mathrm{Tr}\,P\{\rho-\gamma\sigma\ge0\}\rho$
-- statement:
--   Let $\rho\ge0$ with $\mathrm{Tr}\,\rho\le1$ and $\sigma\ge0$ with $\ker\sigma\subseteq\ker\rho$, let $\gamma>0$ with $\log\gamma>S(\rho\|\sigma)=\mathrm{Tr}\,\rho(\log\rho-\log\sigma)$, and $P=P\{\rho-\gamma\sigma\ge0\}$. Then
--   $$\mathrm{Tr}\,P\rho\le\frac{\mathrm{Tr}\,\rho(\log\rho-\log\sigma)^2-[S(\rho\|\sigma)]^2}{[\log\gamma-S(\rho\|\sigma)]^2}.$$
--
--   Differences from the source:
--   - correction: $\rho\ge0$ → $\rho\ge0$ with $\mathrm{Tr}\,\rho\le1$; reason: false whenever $\mathrm{Tr}\,\rho>1$: $1\times1$, $\rho=t>1$, $\sigma=1$, any $\log\gamma>t\log t$ gives $P=0$ (e.g. $t=2$, $\log\gamma=1.5$), left side $0$, right side $t(1-t)(\log t)^2/(\log\gamma-t\log t)^2<0$; the paper's rewrite (A13) uses $\mathrm{Tr}\,\rho=1$, and for $\mathrm{Tr}\,\rho\le1$ it gives the smaller numerator $\mathrm{Tr}\,\rho(\log\rho-\log\sigma)^2-(2-\mathrm{Tr}\,\rho)S^2$; every use ((61), (95)) has $\rho$ a state; excluded: $\mathrm{Tr}\,\rho>1$
--   - encoding: supports left implicit → $\ker\sigma\subseteq\ker\rho$; reason: otherwise $S(\rho\|\sigma)=+\infty$ and the hypothesis $\log\gamma>S$ cannot hold; with it $S$ is the real value
--   - encoding: $\log\gamma$ → $\gamma>0$; reason: nondegeneracy: $\log\gamma$ is defined
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Lemma 6, p. 19, Eq. (A12)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Lemma 6** (corrected: `Tr ρ ≤ 1`; arXiv:1205.1712v3, Lemma 6, p. 19, Eq. (A12)). For
`ρ ≥ 0` with `Tr ρ ≤ 1` (false as printed when `Tr ρ > 1`), `σ ≥ 0` with `ker σ ⊆ ker ρ`, `γ > 0`
with `log γ > S(ρ‖σ) = Tr ρ(log ρ − log σ)` and `P = P{ρ − γσ ≥ 0}`:
`Tr Pρ ≤ (Tr ρ(log ρ − log σ)^2 − [S(ρ‖σ)]^2)/[log γ − S(ρ‖σ)]^2`. -/
theorem lemma_6 {d : Type} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re ≤ 1) (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ)
    (γ : ℝ) (hγ : 0 < γ)
    (hS : relEntR ρ σ < Real.log γ) :
    (projNonneg (ρ - (γ : ℂ) • σ) * ρ).trace.re ≤
      (relEntSecond ρ σ - relEntR ρ σ ^ 2) / (Real.log γ - relEntR ρ σ) ^ 2 := by sorry

end UnifiedStrongConverse
