-- Prove2me | Theorems.hex_c9.hex_17.Thm_HighUncertHT_Game_lindley_upper
-- name    : HighUncertHT.Game.lindley_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:28:26.017853+00:00
-- url     : https://prove2.me/theorems/c917180d-df2f-5b59-af7e-85e09bb63e76
-- title:
--   Verification upper bound: $\mathbb E\int e^{-t}W^n_{\lfloor nt\rfloor}dt\le u(0)+\eta$
-- statement:
--   Verification upper bound for the discounted Lindley functional.
--
--   Let $u$ be a classical solution of (HJB): $u\in C^2[0,\infty)$, $\sum_{\ell=1}^L H^\ell(u'(w),u''(w))-u(w)+w=0$ for $w\ge0$, $u'(0)=0$, and $|u(w)|\le C(1+w)$. For the $n$-th system and an admissible control $a^n$ of the adversary with job-size sequence $(J^n_k)_{k\ge1}$, let $W^n_k$ be the Lindley chain of §7,
--   $$W^n_0=0,\qquad W^n_{k}=\Big(W^n_{k-1}+n^{-1/2}\Big(\sum_{\ell}J^{\ell n}_{k}-1\Big)\Big)^+ .$$
--   Then for every $\eta>0$ there is $N$ such that for all $n\ge N$ and **every** admissible control $a^n$,
--   $$\mathbb E\int_0^\infty e^{-t}\,W^n_{\lfloor nt\rfloor}\,dt\;\le\;u(0)+\eta .$$
--
--   By (57), $W^n_{\lfloor nt\rfloor}$ is uniformly within $2n^{-1/2}$ of the scaled total workload $\hat W^{tot,n}_t$, so this is the workload form of the upper bound (47), $\limsup_n C^n(\beta^{*n}(a^n),a^n)\le V(0)$. It is obtained by the discrete verification argument of §7 (Taylor expansion (63) along the chain, with (HJB) and $H^{\ell n}\to H^\ell$) run with the inequality in the direction that holds for an arbitrary control.
--
--   **Formalization Note** The chain is the platform definition `lindley n ω` applied to the job-size sequence $\omega$ distributed according to `g.law`; the expectation is a lower Lebesgue integral in $[0,\infty]$.
-- source:
--   Atar, Castiel, Shadmi, arXiv:2204.05733v1, §6, eq. (47), p. 28, in the workload form via (57), proved by the verification argument of §7, eqs. (57)-(67), pp. 31-36

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_5f.hex_d3.Def_HighUncertHT_Game_HJB
import Definitions.hex_73.hex_35.Def_HighUncertHT_Game_Lindley

namespace HighUncertHT.Game

open MeasureTheory Filter

theorem lindley_upper {L : ℕ} (S : Setting L) (u : ℝ → ℝ) (hu : IsClassicalSolution S u)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ g : AdversaryControl S n,
      ∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-t) * lindley n ω ⌊(n : ℝ) * t⌋₊)) ∂g.law ≤
        ENNReal.ofReal (u 0 + η) := by sorry

end HighUncertHT.Game
