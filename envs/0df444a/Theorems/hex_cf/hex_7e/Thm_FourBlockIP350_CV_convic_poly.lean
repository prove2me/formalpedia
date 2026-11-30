-- Prove2me | Theorems.hex_cf.hex_7e.Thm_FourBlockIP350_CV_convic_poly
-- name    : FourBlockIP350.CV.convic_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:53.396389+00:00
-- url     : https://prove2.me/theorems/cf7e90a6-5698-4065-947a-106ee1e358ea
-- title:
--   Polynomial-time minimization of discrete convic functions on a ball (VGZC20)
-- statement:
--   This is the discrete convic minimization theorem of Veselov, Gribanov, Zolotykh and Chirkov (Theorem 2.9 of the 4-block paper), stated in the binary polynomial-time calculus used throughout this mission.
--
--   Let $\beta$ be a type of *contexts* with a binary encoding. Suppose we are given three polynomial-time computable maps:
--
--   1. a dimension map $d:\beta\to\mathbb N$,
--   2. a radius map $\rho:\beta\to\mathbb N$,
--   3. an evaluation map $J:\beta\times\mathbb Z^{*}\to\mathbb Z$, where $J(c,w)$ is the value at the integer vector $w$ of the function attached to context $c$.
--
--   For a context $c$ write
--   $$
--   D_c=\{\,w\in\mathbb Z^{d(c)}:\ \|w\|_2\le\rho(c)\,\}
--   $$
--   for the lattice points of the closed Euclidean ball of radius $\rho(c)$. Then there is a polynomial-time computable algorithm $m:\beta\times\{()\}^{*}\to\mathbb Z^{*}$, which reads a context $c$ and a unary padding word $p$, with the following property. Whenever $d(c)>0$, the padding satisfies
--   $$
--   |p|\ \ge\ \mathrm{convNeed}(d(c))=2^{2^{4d(c)+16}},
--   $$
--   and the function $w\mapsto J(c,w)$ is discrete convic on $D_c$, the output $m(c,p)$ is the coordinate list of a point $z\in D_c$ with
--   $$
--   J(c,z)\le J(c,w)\qquad\text{for all } w\in D_c .
--   $$
--
--   The padding absorbs the factor $2^{O(d^2\log(d+1))}$ in the running time of the VGZC algorithm, so the remaining cost is polynomial in the input length, which matches the bound $2^{O(d^2\log(d+1))}(\log(2+\rho))^{O(1)}$ of the source. In the 4-block algorithm, this theorem minimizes the penalized value function over the global variables, so it is the only black box left in the proof of the main theorem.
--
--   **Formalization Note** The predicate is `FourBlockIP350.CV.CMSpec` from the definition `FourBlockIP350_CV_Spec`. Polynomial-time computability is `OAI.MetricKMedian.Binary.Automatic.Poly`.
-- source:
--   Jansen, Ohnesorge, Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming, Theorem 2.9 (p. 6), citing Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598, Theorem 1

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_4e.hex_0c.Def_FourBlockIP350_CV_Spec

namespace FourBlockIP350.CV
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem convic_poly {β : Type} [Coding β] (d ρ : β → ℕ) (hd : Poly d) (hρ : Poly ρ)
    (J : β × List ℤ → ℤ) (hJ : Poly J) :
    ∃ m : β × List Unit → List ℤ, Poly m ∧ CMSpec d ρ J m := by sorry

end FourBlockIP350.CV
