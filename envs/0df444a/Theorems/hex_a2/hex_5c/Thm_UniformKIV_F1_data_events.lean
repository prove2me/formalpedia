-- Prove2me | Theorems.hex_a2.hex_5c.Thm_UniformKIV_F1_data_events
-- name    : UniformKIV.F1_data_events
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:34:36.115556+00:00
-- url     : https://prove2.me/theorems/a25cd0dd-dcbc-5c82-a9ec-e32b6e685d16
-- title:
--   The ten sample events of Theorem F.1 hold with probability at least $1-10\eta$
-- statement:
--   Let $(Z_i,X_i,Y_i)_{i\le n}$, $n\ge1$, be an i.i.d. sample from a KIV model satisfying the standing conditions: bounded features $\|\psi(x)\|\le\kappa_x$, $\|\phi(z)\|\le\kappa_z$, bounded residuals $|\varepsilon|\le\bar\sigma$ with $\mathbb E[\varepsilon\mid Z]=0$, and separable feature spaces. Let $\mu>0$ and $\eta\in(0,1)$. Then
--
--   $$\mathbb P\big(\text{the sample violates one of the ten events of `F1Good`}\big)\le 10\eta .$$
--
--   The ten events are the operator and second-moment bounds of Lemmas E.3, E.4, E.5 and F.5–F.8: $\|\hat S-S\|\le\tilde\gamma_1$, $\|\mathbb E_n[\phi(Z)\varepsilon]\|\le\tilde\gamma_2$, $\|\hat S_z-S_z\|\le\tilde\gamma_z$, $\|(S_z+\mu)^{-1}(\hat S_z-S_z)\|\le\delta_z$, $\|(\hat S_z-S_z)(S_z+\mu)^{-1/2}\|\le\delta'_z$, $\mathbb E_n\|\phi(Z_i)\varepsilon_i\|^2\le\gamma'$, $\mathbb E_n\|(S_z+\mu)^{-1}\phi(Z_i)\varepsilon_i\|^2\le\gamma''$, and the three empirical second moments of Lemma F.8. Each one is a Bernstein inequality (Lemma B.7) for an i.i.d. average in a Hilbert space, and fails with probability at most $\eta$.
--
--   This is the probabilistic half of Theorem F.1: on these events, the deterministic estimates of Lemmas F.10 and F.12 control the feasible bootstrap error conditionally on the data.
--
--   **Formalization Note.** The probability is the (outer) measure under the product law `sampleLaw M n` of the complement of `F1Good`, so no measurability of the events is presupposed. Event 5 is stated in the form $\|(\hat S_z-S_z)(S_z+\mu)^{-1}u\|\le\delta'_z\langle u,(S_z+\mu)^{-1}u\rangle^{1/2}$, which the Hilbert–Schmidt bound of Lemma F.7 implies.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Lemma E.3 (pp. 56–57), Lemma E.4 (p. 57), Lemma E.5 (p. 57), Lemmas F.5–F.8 (pp. 73–76), Lemma B.7 (p. 36), union bound in the proof of Theorem F.1 (pp. 87–88).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates
import Definitions.hex_7e.hex_90.Def_UniformKIV_F1Events

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.F1_data_events {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (μ η : ℝ) (hμ : 0 < μ) (hη0 : 0 < η) (hη1 : η < 1) :
    (sampleLaw M n {D | ¬ F1Good M κx κz σbar n D μ η}).toReal ≤ 10 * η := by sorry
