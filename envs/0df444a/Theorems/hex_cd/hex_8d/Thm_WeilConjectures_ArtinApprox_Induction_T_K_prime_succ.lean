-- Prove2me | Theorems.hex_cd.hex_8d.Thm_WeilConjectures_ArtinApprox_Induction_T_K_prime_succ
-- name    : WeilConjectures.ArtinApprox.Induction.T_K_prime_succ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:31.636981+00:00
-- url     : https://prove2.me/theorems/cd8dba4c-5b1b-52af-888b-2859f94c9384
-- title:
--   The induction step of Artin approximation
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. `T_K K n` implies `T_K' K (n+1)`.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.1 and its proof by induction on n, p. 15–17. M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty
import Definitions.hex_0d.hex_20.Def_WeilConjectures_ArtinApprox_ChainRule

open WeilConjectures WeilConjectures.ArtinApprox
open IsLocalRing
universe u
variable {K : Type u} [Field K]
attribute [local instance] WeilConjectures.ArtinApprox.ChainRule.isDomain_mvPowerSeries

theorem WeilConjectures.ArtinApprox.Induction.T_K_prime_succ {n : ℕ} (hT : T_K K n) : T_K' K (n + 1) := by sorry
