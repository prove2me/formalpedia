-- Prove2me | Theorems.hex_da.hex_7c.Thm_OpenProblems_QEDE018_tileProb_tendsto_one_of_one_le
-- name    : OpenProblems.QEDE018.tileProb_tendsto_one_of_one_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:07:29.728044+00:00
-- url     : https://prove2.me/theorems/da7cfd62-42ae-57ac-818e-725b7c36b7bb
-- title:
--   Random Wang tiles tile the plane with high probability when $\lambda\ge1$
-- statement:
--   Let $T=(T_1,\dots,T_n)$ be a tuple of Wang tiles over the colour set $[c]=\{0,\dots,c-1\}$; tile $T_i$ has north, east, south and west colours $N(T_i),E(T_i),S(T_i),W(T_i)$, and tiles may not be rotated. The tuple tiles $\mathbb Z^2$ if there is a placement $f:\mathbb Z^2\to[n]$ with $E(T_{f(x,y)})=W(T_{f(x+1,y)})$ and $N(T_{f(x,y)})=S(T_{f(x,y+1)})$ for all $x,y$. Write $P_c(n)$ for the probability that $n$ independent tiles, all of whose $4n$ edge colours are independent and uniform on $[c]$, tile $\mathbb Z^2$ (the definition `tileProb` of QED-E018).
--
--   For every real $\lambda\ge1$,
--   $$\lim_{c\to\infty}P_c\bigl(\lfloor\lambda c^2\rfloor\bigr)=1.$$
--
--   This is the supercritical and critical half of QED-E018: at density $n\approx\lambda c^2$ with $\lambda\ge1$, a random tile set tiles the plane almost surely in the limit, including at the critical value $\lambda=1$.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018

namespace OpenProblems.QEDE018
theorem tileProb_tendsto_one_of_one_le (l : ℝ) (hl : 1 ≤ l) :
    Filter.Tendsto (fun c : ℕ => tileProb c ⌊l * (c : ℝ) ^ 2⌋₊) Filter.atTop (nhds 1) := by sorry
end OpenProblems.QEDE018
