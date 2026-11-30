-- Prove2me | Theorems.hex_99.hex_7d.Thm_MemOracleLB_Optimization_T33_exposed_entropy_le
-- name    : MemOracleLB.Optimization.T33.exposed_entropy_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:25.050637+00:00
-- url     : https://prove2.me/theorems/997db4f9-8725-5972-b76d-89c023ec902c
-- title:
--   Exposing a row does not increase Gaussian relative entropy
-- statement:
--   Let $m\ge0$, let $\mu$ be a probability measure on $\mathbb R^{m+1}$ and let $x\in\mathbb R^{m+1}$. Let $\Pi_x:\mathbb R^{m+1}\to\mathbb R^{m}$ be the map `perpendicularCoordinates x`: apply the Householder reflection sending $x/\|x\|$ to the last basis vector $e_{m+1}$ (the identity when $x/\|x\|=e_{m+1}$) and keep the first $m$ coordinates. Then $\Pi_x$ is measurable and
--
--   $$
--   D_{\mathrm{KL}}\bigl((\Pi_x)_\#\mu\,\|\,\gamma_m\bigr)\le D_{\mathrm{KL}}(\mu\,\|\,\gamma_{m+1}).
--   $$
--
--   The map $\Pi_x$ sends $\gamma_{m+1}$ to $\gamma_m$, so this is data processing. It gives inequality (7), $K_{d-1}\le K_d-k_r$, for the rows projected orthogonally to an exposed row.
-- source:
--   Vempala, A Nearly Quadratic Lower Bound for Linear Optimization over Convex Bodies in the Membership Oracle Model (STOC 2027 #365), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/365.pdf, proof of Theorem 3.3, inequality (7) (PDF p.16, printed p.15); Lemma 2.1(b)

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.T33

theorem exposed_entropy_le {m : ℕ} (μ : Measure (E (m + 1))) [IsProbabilityMeasure μ]
    (x : E (m + 1)) :
    Measurable (perpendicularCoordinates x) ∧
      gaussianEntropy (μ.map (perpendicularCoordinates x)) ≤ gaussianEntropy μ := by sorry

end MemOracleLB.Optimization.T33
