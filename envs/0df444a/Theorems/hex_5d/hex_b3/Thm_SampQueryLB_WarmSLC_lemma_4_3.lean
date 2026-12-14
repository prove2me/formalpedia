-- Prove2me | Theorems.hex_5d.hex_b3.Thm_SampQueryLB_WarmSLC_lemma_4_3
-- name    : SampQueryLB.WarmSLC.lemma_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T14:53:01.185506+00:00
-- url     : https://prove2.me/theorems/5db32822-f9b3-5657-93b1-c38fc3b9202e
-- title:
--   Lemma 4.3 — linear representation of the fields
-- statement:
--   Consider the hard family of §4.1, with the features
--   $$\Phi_{i,p}(x)=\sqrt n\,a_{i,p}\,C_i(x)\,\psi_i\Big(\frac{x_i}{\|x_i\|},\dots,\frac{x_h}{\|x_h\|}\Big)^{\otimes p},\qquad \Phi_i(x)=\bigoplus_{p\in\mathcal P}\Phi_{i,p}(x),$$
--   set to $0$ whenever a participating block vanishes, and the angular functions $F^\Xi_{i,p}(u_i,\dots,u_h)=\sqrt n\,a_{i,p}\langle\Xi_{i,p},\psi_i(u_i,\dots,u_h)^{\otimes p}\rangle$, $F^\Xi_i=\sum_{p\in\mathcal P}F^\Xi_{i,p}$.
--
--   **Lemma 4.3 (Linear representation).** The features $\Phi_{i,p}$ and $\Phi_i$ are globally smooth. For every coefficient realization $\Xi$ and every $x$,
--   $$C_i(x)F^\Xi_{i,p}\Big(\frac{x_i}{\|x_i\|},\dots,\frac{x_h}{\|x_h\|}\Big)=\langle\Xi_{i,p},\Phi_{i,p}(x)\rangle,\qquad C_i(x)F^\Xi_i\Big(\frac{x_i}{\|x_i\|},\dots,\frac{x_h}{\|x_h\|}\Big)=\langle\Xi_i,\Phi_i(x)\rangle. \tag{27}$$
--   The derivatives are also linear in the Gaussian coefficients: for every direction $v\in\mathbb R^{(h+1)n}$,
--   $$D_v\Big[C_i(x)F^\Xi_i\Big(\frac{x_i}{\|x_i\|},\dots,\frac{x_h}{\|x_h\|}\Big)\Big]=\langle\Xi_i,D_v\Phi_i(x)\rangle .$$
--
--   **Formalization Note.** The statement is for every block dimension $n$ and every level $i$. "Globally smooth" is `ContDiff ℝ ∞`. The feature $\Phi_{i,p}(x)$ is `feat i p x`, a vector of the whole coefficient space $G_n$ supported on block $(i,p)$, so $\langle\Xi_{i,p},\Phi_{i,p}(x)\rangle$ is the inner product `⟪Ξ, feat i p x⟫` in $G_n$; likewise $\Phi_i$ is `featLevel i`. The direction of a zero block is $0$ and $C_i$ vanishes there, which is the zero-extension convention of the paper. $D_v$ is the Fréchet derivative applied to $v$.
--
--   Differences from the source: none.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 30, Lemma 4.3 (PDF p. 33)

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.WarmSLC

/-- Lemma 4.3 (Linear representation). The features `Φ_{i,p}` and `Φ_i` are globally smooth. For
every coefficient realization `Ξ`, `C_i(x) F^Ξ_{i,p}(x_i/‖x_i‖, …, x_h/‖x_h‖) = ⟨Ξ_{i,p}, Φ_{i,p}(x)⟩`
and `C_i(x) F^Ξ_i(x_i/‖x_i‖, …) = ⟨Ξ_i, Φ_i(x)⟩` (27), where `F^Ξ_i = Σ_p F^Ξ_{i,p}`; and the
derivatives are linear in the coefficients: `D_v [C_i(x) F^Ξ_i(…)] = ⟨Ξ_i, D_v Φ_i(x)⟩` for every
direction `v`. -/
theorem lemma_4_3 (n : ℕ) (i : Lvl n) :
    (∀ p : Deg n, ContDiff ℝ ∞ (feat i p)) ∧ ContDiff ℝ ∞ (featLevel i) ∧
    ∀ Ξ : Coef n,
      (∀ (p : Deg n) (x : Point (dn n)), Ccut i x * angF Ξ i p (dir x) = ⟪Ξ, feat i p x⟫) ∧
      (∀ x : Point (dn n), Ccut i x * ∑ p : Deg n, angF Ξ i p (dir x) = ⟪Ξ, featLevel i x⟫) ∧
      (∀ x v : Point (dn n),
        fderiv ℝ (fun y : Point (dn n) => Ccut i y * ∑ p : Deg n, angF Ξ i p (dir y)) x v =
          ⟪Ξ, fderiv ℝ (featLevel i) x v⟫) := by sorry

end SampQueryLB.WarmSLC
