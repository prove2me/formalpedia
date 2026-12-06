-- Prove2me | Theorems.hex_77.hex_0e.Thm_OpenProblems_QEDE018_tileProb_le_witProb_add
-- name    : OpenProblems.QEDE018.tileProb_le_witProb_add
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:07:38.600692+00:00
-- url     : https://prove2.me/theorems/770ec596-15fc-564a-a651-28640aa71683
-- title:
--   Subcritical random Wang tiles: tilings come from small periodic witnesses
-- statement:
--   Let $T=(T_1,\dots,T_n)$ be a tuple of Wang tiles over the colour set $[c]=\{0,\dots,c-1\}$; tile $T_i$ has north, east, south and west colours $N(T_i),E(T_i),S(T_i),W(T_i)$, and tiles may not be rotated. The tuple tiles $\mathbb Z^2$ if there is a placement $f:\mathbb Z^2\to[n]$ with $E(T_{f(x,y)})=W(T_{f(x+1,y)})$ and $N(T_{f(x,y)})=S(T_{f(x,y+1)})$ for all $x,y$. Write $P_c(n)$ for the probability that $n$ independent tiles, all of whose $4n$ edge colours are independent and uniform on $[c]$, tile $\mathbb Z^2$ (the definition `tileProb` of QED-E018).
--
--   An injective periodic witness of size $a\ge1$ for $T$ consists of an injective labelling $\varphi:[a]\to[n]$ and two commuting permutations $r,u$ of $[a]$ generating a transitive action, such that $$E(T_{\varphi(t)})=W(T_{\varphi(r t)}),\qquad N(T_{\varphi(t)})=S(T_{\varphi(u t)})\qquad(t\in[a]).$$ Write $Q_c(n,K)$ for the probability that $n$ uniformly random tiles have such a witness of some size $1\le a\le K$ (`witProb c n K`). For $a\ge1$ let $w(a)$ be the number of ordered pairs of commuting permutations of $[a]$ generating a transitive action, $\kappa(a)=w(a)/a!$, and $\mu_K(\lambda)=\sum_{a=1}^{K}\kappa(a)\lambda^a$.
--
--   Let $0<\lambda<1$ and $\varepsilon>0$. Then there is $K$ such that for all sufficiently large $c$, with $n=\lfloor\lambda c^2\rfloor$,
--   $$P_c(n)\le Q_c(n,K)+\varepsilon.$$
--
--   This is the core upper bound of QED-E018 in the subcritical regime: up to probability $\varepsilon$, a random tile set that tiles the plane already contains an injective periodic witness of bounded size; aperiodic tilings and tilings with only large periods are asymptotically negligible.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness

namespace OpenProblems.QEDE018
theorem tileProb_le_witProb_add (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ c : ℕ in Filter.atTop,
      tileProb c ⌊l * (c : ℝ) ^ 2⌋₊ ≤ witProb c ⌊l * (c : ℝ) ^ 2⌋₊ K + ε := by sorry
end OpenProblems.QEDE018
