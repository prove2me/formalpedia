-- Prove2me | Theorems.hex_a7.hex_04.Thm_Avram2004_EX_S_gap_BV
-- name    : Avram2004.EX.S_gap_BV
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:41.45764+00:00
-- url     : https://prove2.me/theorems/a7048e77-72dc-58ff-bc16-3c15179c63d8
-- title:
--   Gap estimate when $W^{(q)}(0+)>0$
-- statement:
--   Throughout, $X=(X_t)_{t\ge0}$ is a spectrally negative Lévy process on a probability space $(\Omega,\mathcal F,P)$ (a Lévy process with no positive jumps and non-monotone paths), Lévy with respect to a filtration $(\mathcal F_t)$, with Laplace exponent $\psi(\beta)=\log E[e^{\beta X_1}]$ and right inverse $\Phi(q)=\sup\{\beta\ge0:\psi(\beta)=q\}$. $W^{(q)}$ denotes the $q$-scale function ($W^{(q)}=0$ on $(-\infty,0)$ and $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx=1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$), and for the process started at $x$, $T_a^-=\inf\{t>0:x+X_t\le a\}$ and $T_b^+=\inf\{t>0:x+X_t\ge b\}$ (with $\inf\emptyset=\infty$). We write $Z^{(q)}_v$-type functions as $\mathcal Z(q,v,x)=e^{vx}\bigl(1+(q-\psi(v))\int_0^x e^{-vy}W^{(q)}(y)\,dy\bigr)$.
--
--   Assume the standing assumptions of the paper (absolute continuity (AC) of the transition laws). Let $q>0$, $k>0$ and suppose $W^{(q)}$ is bounded below on $(0,\infty)$ by a positive constant. For the process started at $0$ let $D_\varepsilon=e^{-qT_\varepsilon^+}\mathbf 1\{T^-_{\varepsilon-k}<T^+_\varepsilon<T^-_{-k}\}$. Then
--
--   $$\lim_{\varepsilon\downarrow0}\frac{E[D_\varepsilon]}{\varepsilon}=0.$$
--
--   Since $E[D_\varepsilon]=W^{(q)}(k)/W^{(q)}(k+\varepsilon)-W^{(q)}(k-\varepsilon)/W^{(q)}(k)$, this gives the differentiability of $W^{(q)}$ in the bounded-variation case.
--
--   **Formalization Note** This is one of the intermediate lemmas of a decomposition of Theorem 1 of the paper; `WW P X q` is $W^{(q)}$, `ZZ P X q v x` is $\mathcal Z(q,v,x)$, `kap P X q` is $\Phi(q)$, `wexp X q v x T` is $e^{-qT+v(x+X_T)}\mathbf 1_{T<\infty}$.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Exit problems for spectrally negative Lévy processes and applications to (Canadized) Russian options, Ann. Appl. Probab. 14(1), 215-238, https://arxiv.org/abs/math/0402034, Section 3, proof of Theorem 1 (differentiability of $W^{(q)}$)

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004.Markov92562e40

namespace Avram2004.EX

theorem S_gap_BV {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {q k : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hW0 : ∃ c > 0, ∀ x > 0, c ≤ WW P X q x) :
    Tendsto (fun ε => (∫ ω, gapD X q k ε ω ∂P) / ε) (𝓝[>] 0) (𝓝 0) := by sorry

end Avram2004.EX
