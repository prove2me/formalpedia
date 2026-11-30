-- Prove2me | Theorems.hex_a5.hex_8d.Thm_BosonicResources_weyl_orthogonality
-- name    : BosonicResources.weyl_orthogonality
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T07:54:53.57274+00:00
-- url     : https://prove2.me/theorems/a58d5042-245d-4ff8-8afa-7a8c701e919c
-- title:
--   Orthogonality relations for Fock matrix elements of the Weyl operators: $\int W(\xi)_{uv}\overline{W(\xi)_{u'v'}}\,d\xi=(2\pi)^n\delta_{uu'}\delta_{vv'}$
-- statement:
--   Consider $n$ bosonic modes with quadratures $\hat r=(\hat q_1,\hat p_1,\dots,\hat q_n,\hat p_n)$ and the Weyl (displacement) operators $W(\xi)=e^{i\xi\cdot\hat r}$, $\xi\in\mathbb R^{2n}$. For occupation vectors $u,v\in\mathbb N^{n}$ write $W(\xi)_{uv}=\langle u|W(\xi)|v\rangle$ for the matrix elements in the Fock basis. Then for all $u,v,u',v'\in\mathbb N^n$ the function $\xi\mapsto W(\xi)_{uv}\,\overline{W(\xi)_{u'v'}}$ is integrable on $\mathbb R^{2n}$ and
--
--   $$
--   \int_{\mathbb R^{2n}}W(\xi)_{uv}\;\overline{W(\xi)_{u'v'}}\;d\xi\;=\;(2\pi)^{n}\,\delta_{uu'}\,\delta_{vv'} .
--   $$
--
--   For one mode, with $z=(-\xi_p+i\xi_q)/\sqrt2$ and $D(z)=e^{z\hat a^\dagger-\bar z\hat a}$, this reads $\int_{\mathbb C}\langle m|D(z)|k\rangle\,\overline{\langle m'|D(z)|k'\rangle}\,d^2z=\pi\,\delta_{mm'}\delta_{kk'}$.
--
--   These relations say that the functions $(2\pi)^{-n/2}W(\cdot)_{uv}$ form an orthonormal family in $L^2(\mathbb R^{2n})$. They are the trace formula $\operatorname{Tr}(\rho\hat O)=(2\pi)^n\int W_\rho W_{\hat O}$ of the source, written for the matrix units $|v\rangle\langle u|$ and in terms of characteristic functions instead of Wigner functions, and they are the basis of the Parseval identity for the Weyl transform (`BosonicResources.weyl_parseval`).
--
--   **Formalization Note** $W(\xi)_{uv}$ is the published kernel `Support50.P14.oscillatorWeylKernel ξ u v`, the product over the modes of the Fock matrix elements `Dependency50.P39.displacementMatrix` of $D(z_j)$, $z_j=(-\xi_{p,j}+i\xi_{q,j})/\sqrt2$; coordinates are interleaved, `(j, 0)` $=q_j$ and `(j, 1)` $=p_j$, and $d\xi$ is Lebesgue measure on $\mathbb R^{n\times2}$.
-- source:
--   Chen, Mele, Fanizza, Li, Mann, Huang, Chen, Preskill, What resources are needed for optimal learning of bosonic Gaussian states?, https://arxiv.org/abs/2603.18136, Sec. 2: "Any observable expectation value can be computed using Wigner functions according to Tr(ρÔ) = (2π)^n ∫ d^{2n}r W_ρ(r) W_Ô(r)" (applied to Fock matrix units, in Fourier form); see also Wigner quasiprobability distribution, Wikipedia, https://en.wikipedia.org/wiki/Wigner_quasiprobability_distribution#Mathematical_properties, properties 6 and 7

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorWeylKernel)

open MeasureTheory

namespace BosonicResources

/-- **Orthogonality relations for the Fock matrix elements of the Weyl operators.**
For occupation vectors `u, v, u', v' ∈ ℕⁿ`, with `W(ξ) = e^{iξ·r̂}` the Weyl (displacement) operator at
`ξ ∈ ℝ²ⁿ` and `W(ξ)_{uv} = ⟨u|W(ξ)|v⟩`,

`∫_{ℝ²ⁿ} W(ξ)_{uv} · conj(W(ξ)_{u'v'}) dξ = (2π)ⁿ δ_{uu'} δ_{vv'}`,

and the integrand is integrable.

**Formalization Note.** `W(ξ)_{uv}` is the published `Support50.P14.oscillatorWeylKernel ξ u v`
(`∏ⱼ ⟨uⱼ|D(zⱼ)|vⱼ⟩`, `zⱼ = (−ξ_{p,j} + i ξ_{q,j})/√2`, interleaved coordinates `(j, 0) = q_j`, `(j, 1) = p_j`); `dξ` is
Lebesgue measure on `ℝ^{n × 2}`. For one mode this is `∫_ℂ ⟨m|D(z)|k⟩ conj(⟨m'|D(z)|k'⟩) d²z = π δ_{mm'} δ_{kk'}`
(`d²z = dξ_q dξ_p / 2`). -/
theorem weyl_orthogonality {n : ℕ} (u v u' v' : Occupation (Fin n)) :
    Integrable (fun ξ : Fin n × Fin 2 → ℝ =>
      oscillatorWeylKernel ξ u v * star (oscillatorWeylKernel ξ u' v')) ∧
    ∫ ξ : Fin n × Fin 2 → ℝ, oscillatorWeylKernel ξ u v * star (oscillatorWeylKernel ξ u' v') =
      if u = u' ∧ v = v' then (((2 * Real.pi) ^ n : ℝ) : ℂ) else 0 := by sorry

end BosonicResources
