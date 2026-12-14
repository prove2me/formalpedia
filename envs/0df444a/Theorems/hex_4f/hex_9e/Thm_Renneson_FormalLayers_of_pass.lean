-- Prove2me | Theorems.hex_4f.hex_9e.Thm_Renneson_FormalLayers_of_pass
-- name    : Renneson.FormalLayers.of_pass
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:20:01.148094+00:00
-- url     : https://prove2.me/theorems/4f9e7cba-5ead-5643-9c6c-7ff90898fb8a
-- title:
--   Soundness of the tape check: a passing certificate excludes every profile
-- statement:
--   Fix a natural number $n$ and a *tape* $\theta=(\theta_0,\theta_1,\dots)$, a finite list of natural numbers (`Tape`). Let `Var` be the variable set of Section 9.6 (coordinates $p_{m,j}$, $x_{m,j,t,r}$, $R_{t,r}$, $T$, $U_s$, $q_k$, $v_{s,i}$, $Z_{s,i,j}$ with integer or natural indices).
--
--   *The system.* The explicit sparse system `matrix n` has rows $\rho$ indexed by the row labels of Section 9.6 (the class relations, caps and rank identities (E2)–(E12), the tail bounds, and the layer and cut rows (L1)–(L6) at the indices used for size $n$). Each row is a linear form $f_\rho(x)=c_\rho+\sum_v a_{\rho,v}x_v$ with rational coefficients, finitely many nonzero, and is either an equality row ($f_\rho=0$) or an inequality row ($f_\rho\le0$). A vector $x:\mathrm{Var}\to\mathbb{R}$ is a *profile* (`Profile n x`) if every coordinate lies in $[0,1]$ and every row holds.
--
--   *The check.* The tape assigns an integer multiplier $y_\rho$ to each row: $\rho$ has a fixed slot number $i$, and $y_\rho$ is read from bits $52(i \bmod 64)$ to $52(i\bmod 64)+51$ of the entry $\theta_{\lfloor i/64\rfloor}$ (taken as $0$ beyond the end of the list), a field value $D$ decoding to $D/2$ if $D$ is even and to $-(\lfloor D/2\rfloor+1)$ if $D$ is odd. Put $w_\rho=y_\rho$ on equality rows and $w_\rho=\max(0,y_\rho)$ on inequality rows. The *score* (`score`) is an integer lower bound, computed with every term rounded down, for $\sum_\rho w_\rho f_\rho(x)$ over all $x\in[0,1]^{\mathrm{Var}}$: the rounded constant part plus, for each variable, the minimum of $0$ and its rounded combined coefficient (for runs of variables whose coefficients are quadratic in the run index, a bound on the minimum of that quadratic). The check `pass` returns true for $(n,\theta)$ exactly when the score is strictly positive.
--
--   **Theorem.**
--   $$\mathrm{pass}(n,\theta)=\mathrm{true}\quad\Longrightarrow\quad\text{for every } x:\mathrm{Var}\to\mathbb{R},\ x \text{ is not a profile for } n .$$
--
--   Indeed, for a profile every row contributes $w_\rho f_\rho(x)\le0$, so the combination is $\le0$, while it is at least the score, which is positive. This is the Farkas-type criterion (L7) of Section 9.6, with the bounds $0\le x_v\le1$ used to charge all residual coefficients. The theorem is proved once for all $n$ and all tapes; no correctness property of the tape encoding is needed.
--
--   Role: for each size $6\le n\le99$ the formal proof stores a tape and establishes `pass n tape = true` by kernel evaluation; this theorem turns those 94 finite checks into the infeasibility of the system. Together with `profiles_feasible` and `concrete_profiles` it yields the contradiction for $6\le n\le99$ in the proof of Theorem 2.1.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalLayers.of_pass` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalLayers/Tape.lean#L82-L83

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalLayers

theorem of_pass (n : ℕ) (t : Tape) (h : pass n t = true) : ∀ x, ¬Profile n x := by sorry
end FormalLayers

end Renneson
