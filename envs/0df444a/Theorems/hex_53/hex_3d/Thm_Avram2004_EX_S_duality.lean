-- Prove2me | Theorems.hex_53.hex_3d.Thm_Avram2004_EX_S_duality
-- name    : Avram2004.EX.S_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:55:02.000127+00:00
-- url     : https://prove2.me/theorems/533d6be0-f79e-4a53-8635-2360e86be5d0
-- title:
--   Duality lemma: $(S_t,S_t-X_t)\overset{d}{=}(X_t-I_t,-I_t)$
-- statement:
--   Throughout, $X=(X_t)_{t\ge0}$ is a spectrally negative Lévy process on a probability space $(\Omega,\mathcal F,P)$ (a Lévy process with no positive jumps and non-monotone paths), Lévy with respect to a filtration $(\mathcal F_t)$, with Laplace exponent $\psi(\beta)=\log E[e^{\beta X_1}]$ and right inverse $\Phi(q)=\sup\{\beta\ge0:\psi(\beta)=q\}$. $W^{(q)}$ denotes the $q$-scale function ($W^{(q)}=0$ on $(-\infty,0)$ and $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx=1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$), and for the process started at $x$, $T_a^-=\inf\{t>0:x+X_t\le a\}$ and $T_b^+=\inf\{t>0:x+X_t\ge b\}$ (with $\inf\emptyset=\infty$). We write $Z^{(q)}_v$-type functions as $\mathcal Z(q,v,x)=e^{vx}\bigl(1+(q-\psi(v))\int_0^x e^{-vy}W^{(q)}(y)\,dy\bigr)$.
--
--   For every fixed $t\ge0$, with $S_t=\sup_{0\le u\le t}X_u$ and $I_t=\inf_{0\le u\le t}X_u$,
--
--   $$(S_t,\,S_t-X_t)\overset{d}{=}(X_t-I_t,\,-I_t).$$
--
--   This is the classical time-reversal (duality) lemma: the reversed process $X_t-X_{(t-s)-}$, $0\le s\le t$, has the same law as $X$ on $[0,t]$.
--
--   **Formalization Note** This is one of the intermediate lemmas of a decomposition of Theorem 1 of the paper; `WW P X q` is $W^{(q)}$, `ZZ P X q v x` is $\mathcal Z(q,v,x)$, `kap P X q` is $\Phi(q)$, `wexp X q v x T` is $e^{-qT+v(x+X_T)}\mathbf 1_{T<\infty}$.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Exit problems for spectrally negative Lévy processes and applications to (Canadized) Russian options, Ann. Appl. Probab. 14(1), 215-238, https://arxiv.org/abs/math/0402034, Section 2/3 (duality lemma used in the proof of Proposition 1)

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004.Markov92562e40

namespace Avram2004.EX

theorem S_duality {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (t : ℝ≥0) :
    P.map (fun ω => (sSup ((fun u => X u ω) '' Icc 0 t),
        sSup ((fun u => X u ω) '' Icc 0 t) - X t ω)) =
      P.map (fun ω => (X t ω - sInf ((fun u => X u ω) '' Icc 0 t),
        -sInf ((fun u => X u ω) '' Icc 0 t))) := by sorry

end Avram2004.EX
