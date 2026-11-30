-- Prove2me | Theorems.hex_4a.hex_aa.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_kkt_region
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.kkt_region
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:01:28.942854+00:00
-- url     : https://prove2.me/theorems/4aaa7399-ae9c-55dd-be91-a9346ce64dd6
-- title:
--   KKT points of the constructed instance lie in solution regions (FGHS22 Lemma 4.3)
-- statement:
--   Let $I$ be a valid abstract instance of Either-Solution(End-of-Line, Iter), and let $f_I:[0,N]^2\to\mathbb R$ be the bicubic gradient-descent function of the FGHS22 construction (§4.1), with side length $N$ and partial derivatives $\partial_x f_I,\partial_y f_I$. Let $z\in[0,1]^2$ and $0\le\varepsilon\le 1/100$, and suppose $z$ is an $\varepsilon$-KKT point of the rescaled function $z\mapsto f_I(Nz)/N$ on the unit square: for each coordinate $i\in\{0,1\}$,
--
--   $$0<z_i\ \Rightarrow\ \partial_i f_I(Nz)\le\varepsilon,\qquad z_i<1\ \Rightarrow\ \partial_i f_I(Nz)\ge-\varepsilon.$$
--
--   Then the unit grid square containing $Nz$, namely $[X,X+1]\times[Y,Y+1]$ with $X=\mathrm{cellIdx}_N(Nz_0)$ and $Y=\mathrm{cellIdx}_N(Nz_1)$, lies in a solution region of the construction.
--
--   This is Lemma 4.3 of FGHS22 transported to the KKT formulation used by 2D-KKT: every approximate KKT point of the constructed instance is located in a square that encodes a solution of the End-of-Line or Iter instance.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1, Lemma 4.3 and its use in Section 4.1.6

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem kkt_region (I : AbsInst) (hI : I.Valid) (z : Fin 2 → ℝ) (ε : ℝ) (hε : ε ≤ 1 / 100)
    (hk : BoxSigns (fun i : Fin 2 => if i = 0 then gridFx I.gridD I.N (I.N * z 0) (I.N * z 1)
      else gridFy I.gridD I.N (I.N * z 0) (I.N * z 1)) z ε) :
    I.CellInRegion (cellIdx I.N (I.N * z 0)) (cellIdx I.N (I.N * z 1)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
