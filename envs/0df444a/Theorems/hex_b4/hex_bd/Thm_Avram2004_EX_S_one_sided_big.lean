-- Prove2me | Theorems.hex_b4.hex_bd.Thm_Avram2004_EX_S_one_sided_big
-- name    : Avram2004.EX.S_one_sided_big
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:19.098129+00:00
-- url     : https://prove2.me/theorems/b4bd4ccc-cfa7-59ed-b933-d5f880cf4468
-- title:
--   Weighted one-sided downward exit, large $v$
-- statement:
--   Throughout, $X=(X_t)_{t\ge0}$ is a spectrally negative Lévy process on a probability space $(\Omega,\mathcal F,P)$ (a Lévy process with no positive jumps and non-monotone paths), Lévy with respect to a filtration $(\mathcal F_t)$, with Laplace exponent $\psi(\beta)=\log E[e^{\beta X_1}]$ and right inverse $\Phi(q)=\sup\{\beta\ge0:\psi(\beta)=q\}$. $W^{(q)}$ denotes the $q$-scale function ($W^{(q)}=0$ on $(-\infty,0)$ and $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx=1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$), and for the process started at $x$, $T_a^-=\inf\{t>0:x+X_t\le a\}$ and $T_b^+=\inf\{t>0:x+X_t\ge b\}$ (with $\inf\emptyset=\infty$). We write $Z^{(q)}_v$-type functions as $\mathcal Z(q,v,x)=e^{vx}\bigl(1+(q-\psi(v))\int_0^x e^{-vy}W^{(q)}(y)\,dy\bigr)$.
--
--   For $q>0$, $v>\Phi(q)$ and $x>0$,
--
--   $$E_x\bigl[e^{-qT_0^-+vX_{T_0^-}};T_0^-<\infty\bigr]=\mathcal Z(q,v,x)-\frac{\psi(v)-q}{v-\Phi(q)}W^{(q)}(x).$$
--
--   This is the analytic continuation in $v$ of the previous identity.
--
--   **Formalization Note** This is one of the intermediate lemmas of a decomposition of Theorem 1 of the paper; `WW P X q` is $W^{(q)}$, `ZZ P X q v x` is $\mathcal Z(q,v,x)$, `kap P X q` is $\Phi(q)$, `wexp X q v x T` is $e^{-qT+v(x+X_T)}\mathbf 1_{T<\infty}$.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Exit problems for spectrally negative Lévy processes and applications to (Canadized) Russian options, Ann. Appl. Probab. 14(1), 215-238, https://arxiv.org/abs/math/0402034, Section 3, (15)

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004.Markov92562e40

namespace Avram2004.EX

theorem S_one_sided_big {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v x : ℝ} (hq : 0 < q) (hvk : kap P X q < v) (hx : 0 < x) :
    ∫ ω, wexp X q v x (Exit.Tminus x X 0 ω) ω ∂P =
      ZZ P X q v x - (Shared.psi P X v - q) / (v - kap P X q) * WW P X q x := by sorry

end Avram2004.EX
