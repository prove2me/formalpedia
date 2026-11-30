-- Prove2me | Theorems.hex_64.hex_a6.Thm_Avram2004_EX_S_exists_filtration
-- name    : Avram2004.EX.S_exists_filtration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:39.797386+00:00
-- url     : https://prove2.me/theorems/64a6b8cc-3883-5672-8a76-eedbb6e3591a
-- title:
--   Existence of a filtration for a Lévy process
-- statement:
--   Throughout, $X=(X_t)_{t\ge0}$ is a spectrally negative Lévy process on a probability space $(\Omega,\mathcal F,P)$ (a Lévy process with no positive jumps and non-monotone paths), Lévy with respect to a filtration $(\mathcal F_t)$, with Laplace exponent $\psi(\beta)=\log E[e^{\beta X_1}]$ and right inverse $\Phi(q)=\sup\{\beta\ge0:\psi(\beta)=q\}$. $W^{(q)}$ denotes the $q$-scale function ($W^{(q)}=0$ on $(-\infty,0)$ and $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx=1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$), and for the process started at $x$, $T_a^-=\inf\{t>0:x+X_t\le a\}$ and $T_b^+=\inf\{t>0:x+X_t\ge b\}$ (with $\inf\emptyset=\infty$). We write $Z^{(q)}_v$-type functions as $\mathcal Z(q,v,x)=e^{vx}\bigl(1+(q-\psi(v))\int_0^x e^{-vy}W^{(q)}(y)\,dy\bigr)$.
--
--   Let $X$ be a spectrally negative Lévy process in the path-level sense (independent and stationary increments, càdlàg paths, no positive jumps). Then there is a filtration $(\mathcal F_t)_{t\ge0}$ (the right-continuous augmentation of the natural filtration, without completion) such that $X$ is adapted and, for every $s,t\ge0$, the increment $X_{s+t}-X_s$ is independent of $\mathcal F_s$.
--
--   **Formalization Note** This is one of the intermediate lemmas of a decomposition of Theorem 1 of the paper; `WW P X q` is $W^{(q)}$, `ZZ P X q v x` is $\mathcal Z(q,v,x)$, `kap P X q` is $\Phi(q)$, `wexp X q v x T` is $e^{-qT+v(x+X_T)}\mathbf 1_{T<\infty}$.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Exit problems for spectrally negative Lévy processes and applications to (Canadized) Russian options, Ann. Appl. Probab. 14(1), 215-238, https://arxiv.org/abs/math/0402034, Section 2 (preliminaries; standard)

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004.Markov92562e40

namespace Avram2004.EX

theorem S_exists_filtration {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Exit.IsSNLevy P X) :
    ∃ 𝓕 : Filtration ℝ≥0 m, Shared.IsSNLevyWrt 𝓕 P X := by sorry

end Avram2004.EX
