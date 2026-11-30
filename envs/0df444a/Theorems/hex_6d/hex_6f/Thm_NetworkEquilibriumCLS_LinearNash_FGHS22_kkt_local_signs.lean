-- Prove2me | Theorems.hex_6d.hex_6f.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_kkt_local_signs
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.kkt_local_signs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:14.321388+00:00
-- url     : https://prove2.me/theorems/6d6f0a06-0297-5521-8013-016308b4f022
-- title:
--   Local sign conditions at an $\varepsilon$-KKT point of the rescaled grid function (FGHS22 §4.3–4.4)
-- statement:
--   Let $F$ be the bicubic grid interpolation of corner data $D$ on $\{0,\dots,N\}^2$ and $\hat f(x)=F(Nx)/N$, so that $\nabla\hat f(x)=\nabla F(Nx)$. Let $\varepsilon\le\tfrac1{100}$ and let $z\in[0,1]^2$ be an $\varepsilon$-KKT point of $\hat f$ on $[0,1]^2$. Let $s$ be the small square with lower-left corner $(\mathrm{cellIdx}(Nz_1),\mathrm{cellIdx}(Nz_2))$ and $(a,b)$ the local coordinates of $Nz$ in it. Then the partial derivatives of the interpolant of $s$ at $(a,b)$ satisfy
--
--   1. $z_1>0\Rightarrow \partial_xf_s(a,b)\le\tfrac1{100}$ and $z_1<1\Rightarrow\partial_xf_s(a,b)\ge-\tfrac1{100}$;
--   2. $z_2>0\Rightarrow \partial_yf_s(a,b)\le\tfrac1{100}$ and $z_2<1\Rightarrow\partial_yf_s(a,b)\ge-\tfrac1{100}$.
--
--   These are the KKT conditions of Definition 2.1 transported to the small square containing the point. They are the input to Lemma 4.3 of FGHS22 in all cases, including the boundary cases (i)–(iii), where only the one-sided conditions are available.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Lemma 4.3 (boundary cases (i)–(iii)) and §4.4 (rescaling), pp. 41–45

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem kkt_local_signs (D : ℤ → ℤ → Corner) (N : ℕ) (z : Fin 2 → ℝ) (ε : ℝ)
    (hε : ε ≤ 1 / 100)
    (hk : BoxSigns (fun i : Fin 2 => if i = 0 then gridFx D N (N * z 0) (N * z 1)
      else gridFy D N (N * z 0) (N * z 1)) z ε) :
    let s := gridSq D (cellIdx N (N * z 0)) (cellIdx N (N * z 1))
    let a := N * z 0 - cellIdx N (N * z 0)
    let b := N * z 1 - cellIdx N (N * z 1)
    (0 < z 0 → s.fx a b ≤ 1 / 100) ∧ (z 0 < 1 → -(1 / 100) ≤ s.fx a b) ∧
    (0 < z 1 → s.fy a b ≤ 1 / 100) ∧ (z 1 < 1 → -(1 / 100) ≤ s.fy a b) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
