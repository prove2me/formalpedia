-- Prove2me | Theorems.hex_b1.hex_b9.Thm_NetworkEquilibriumCLS_LinearNash_KKTRound_rounding_interior
-- name    : NetworkEquilibriumCLS.LinearNash.KKTRound.rounding_interior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:48.928344+00:00
-- url     : https://prove2.me/theorems/b1b9b4b1-9aa0-4372-a4fd-5c5296c1ad3f
-- title:
--   Etessami–Yannakakis rounding keeps interior coordinates interior
-- statement:
--   Let $p$ be an explicit quadratic on $[0,1]^m$ ($m\ge1$) and let $z\in\mathbb Q^m$ be an $\varepsilon$-KKT point of $p$ for the rounding threshold $\varepsilon=\varepsilon(p)$ of FGHS25 Lemma A.1. Let $y$ be the output of the rounding procedure `roundDecode` on $z$. Then:
--
--   1. $y$ has $m$ coordinates and is an exact KKT point of $p$;
--   2. every coordinate with $\tfrac14\le z_i\le\tfrac34$ stays strictly inside the box: $0<y_i<1$.
--
--   Item 1 is the published rounding lemma. Item 2 records that the rounding moves every coordinate by less than the gap scale chosen by the procedure, which is far below $\tfrac14$. Consequently $\partial_ip(y)=0$ exactly for such coordinates, which is how a rounded Lagrangian point yields exact flow conservation.
-- source:
--   Fearnley–Goldberg–Hollender–Savani 2025, Lemma A.1 (rounding of Etessami–Yannakakis 2010), as cited in Lemma 2.2 of the mission paper; strengthened with the interiority clause

import Mathlib
import Definitions.hex_1f.hex_52.Def_NetworkEquilibriumCLS_LinearNash_KKTRounding

namespace NetworkEquilibriumCLS.LinearNash.KKTRound

theorem rounding_interior : ∀ (m : ℕ), 0 < m → ∀ (p : Quadratic m) (z : Fin m → ℚ),
    ApproxQuadraticKKT p (roundEps (encQuadratic p) : ℝ) (fun i => (z i : ℝ)) →
    (roundDecode p (List.ofFn z)).length = m ∧
    QuadraticKKT p (fun i => ((roundDecode p (List.ofFn z)).getD i 0 : ℝ)) ∧
    ∀ i : Fin m, 1 / 4 ≤ z i → z i ≤ 3 / 4 →
      0 < (roundDecode p (List.ofFn z)).getD i 0 ∧ (roundDecode p (List.ofFn z)).getD i 0 < 1 := by sorry

end NetworkEquilibriumCLS.LinearNash.KKTRound
