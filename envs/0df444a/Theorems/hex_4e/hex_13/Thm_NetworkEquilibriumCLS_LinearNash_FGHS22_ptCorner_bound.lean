-- Prove2me | Theorems.hex_4e.hex_13.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_ptCorner_bound
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.ptCorner_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:49:07.774798+00:00
-- url     : https://prove2.me/theorems/4e13a09a-ceb8-50a3-ba05-ace58e93c015
-- title:
--   Corner data of the FGHS22 construction are bounded by $5N+20$
-- statement:
--   Let $(X,Y)$ be a grid point of $\{0,\dots,N\}^2$ carrying any colour and arrow. Its corner data (the value of the colour regime at $(X,Y)$ and the prescribed gradient $-\tfrac12\cdot$arrow) satisfy
--   $$|f(X,Y)|\le 5N+20,\qquad |f_x(X,Y)|\le1,\qquad |f_y(X,Y)|\le1 .$$
--
--   The five regimes of FGHS22 §4.1.2 take the following values on the grid:
--   - red: $x-y+4N+20\in[3N+20,5N+20]$;
--   - orange: $-x-y+4N+10\in[2N+10,4N+10]$;
--   - black: $x+y\in[0,2N]$;
--   - green: $-x-y-10\in[-2N-10,-10]$;
--   - blue: $x-y-2N-20\in[-3N-20,-N-20]$.
--
--   The arrows have length $\tfrac12$. This is the value bound used in Lemma 4.2 to obtain the Lipschitz constant of the interpolated function.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, §4.1.2 (value regimes) and Lemma 4.2 (p.40)

import Mathlib
import Definitions.hex_e7.hex_00.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Colour

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem ptCorner_bound (p : Colour × Arrow) (N X Y : ℤ) (hX0 : 0 ≤ X) (hXN : X ≤ N)
    (hY0 : 0 ≤ Y) (hYN : Y ≤ N) :
    |(ptCorner p N X Y).v| ≤ 5 * N + 20 ∧ |(ptCorner p N X Y).gx| ≤ 1 ∧
      |(ptCorner p N X Y).gy| ≤ 1 := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
