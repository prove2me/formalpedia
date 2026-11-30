-- Prove2me | Theorems.hex_90.hex_1c.Thm_Avram2004_EX_S_one_sided
-- name    : Avram2004.EX.S_one_sided
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:39.896733+00:00
-- url     : https://prove2.me/theorems/901ca706-e675-5bb4-ad23-1cbfd0d3f9bc
-- title:
--   Weighted one-sided downward exit
-- statement:
--   Throughout, $X=(X_t)_{t\ge0}$ is a spectrally negative Lévy process on a probability space $(\Omega,\mathcal F,P)$ (a Lévy process with no positive jumps and non-monotone paths), Lévy with respect to a filtration $(\mathcal F_t)$, with Laplace exponent $\psi(\beta)=\log E[e^{\beta X_1}]$ and right inverse $\Phi(q)=\sup\{\beta\ge0:\psi(\beta)=q\}$. $W^{(q)}$ denotes the $q$-scale function ($W^{(q)}=0$ on $(-\infty,0)$ and $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx=1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$), and for the process started at $x$, $T_a^-=\inf\{t>0:x+X_t\le a\}$ and $T_b^+=\inf\{t>0:x+X_t\ge b\}$ (with $\inf\emptyset=\infty$). We write $Z^{(q)}_v$-type functions as $\mathcal Z(q,v,x)=e^{vx}\bigl(1+(q-\psi(v))\int_0^x e^{-vy}W^{(q)}(y)\,dy\bigr)$.
--
--   For $q>0$, $0\le v<\Phi(q)$ and $x>0$, the variable $e^{-qT_0^-+vX_{T_0^-}}\mathbf 1_{T_0^-<\infty}$ (process started at $x$) is integrable and
--
--   $$E_x\bigl[e^{-qT_0^-+vX_{T_0^-}};T_0^-<\infty\bigr]=\mathcal Z(q,v,x)-\frac{q-\psi(v)}{\Phi(q)-v}W^{(q)}(x).$$
--
--   This is the weighted form of the one-sided exit identity behind (10) and (15).
--
--   **Formalization Note** This is one of the intermediate lemmas of a decomposition of Theorem 1 of the paper; `WW P X q` is $W^{(q)}$, `ZZ P X q v x` is $\mathcal Z(q,v,x)$, `kap P X q` is $\Phi(q)$, `wexp X q v x T` is $e^{-qT+v(x+X_T)}\mathbf 1_{T<\infty}$.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Exit problems for spectrally negative Lévy processes and applications to (Canadized) Russian options, Ann. Appl. Probab. 14(1), 215-238, https://arxiv.org/abs/math/0402034, Section 3, proof of Proposition 1 and (15)

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004.Markov92562e40

namespace Avram2004.EX

theorem S_one_sided {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v x : ℝ} (hq : 0 < q) (hv0 : 0 ≤ v) (hvk : v < kap P X q) (hx : 0 < x) :
    Integrable (fun ω => wexp X q v x (Exit.Tminus x X 0 ω) ω) P ∧
    ∫ ω, wexp X q v x (Exit.Tminus x X 0 ω) ω ∂P =
      ZZ P X q v x - (q - Shared.psi P X v) / (kap P X q - v) * WW P X q x := by sorry

end Avram2004.EX
