-- Prove2me | Theorems.hex_5a.hex_d8.Thm_ProperEqExtensive_Sec3_km_properBR
-- name    : ProperEqExtensive.Sec3.km_properBR
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:11:55.641227+00:00
-- url     : https://prove2.me/theorems/5ad8c0da-505c-572e-98bb-144f1da5591e
-- title:
--   The Kohlberg–Mertens best response is $\varepsilon$-proper
-- statement:
--   Let $V\subset\mathbb R^{\kappa}$ be a finite nonempty set of vertices (pure strategies), $u\in\mathbb R^{\kappa}$ a utility vector, and $0<\varepsilon\le1$. For $s\in V$ let
--
--   $$r(s)=\bigl|\{s'\in V:\ \langle u,s\rangle<\langle u,s'\rangle\}\bigr|$$
--
--   be the number of strictly better vertices. Define the Kohlberg–Mertens distribution and its expectation by
--
--   $$\lambda(s)=\frac{\varepsilon^{r(s)}}{\sum_{t\in V}\varepsilon^{r(t)}},\qquad x=\sum_{s\in V}\lambda(s)\,s .$$
--
--   Then $x$ is an $\varepsilon$-proper best response to $u$ in the sense of Definition 3.1: $\lambda$ has full support on $V$, and $\lambda(s)\le\varepsilon\,\lambda(s')$ whenever $\langle u,s\rangle<\langle u,s'\rangle$.
--
--   This is the "standard approach" of Section 3, the Kohlberg–Mertens (KM) best response. Sort the vertices by utility and give the $i$-th one probability proportional to $\varepsilon^{i}$; here tied vertices share a rank. The construction suffices for normal-form games, where $|V|$ is small. For polytope games it fails, because $|V|$ can be exponential in the input size (Theorem 3.2).
--
--   **Formalization Note** The hypothesis is `IsEpsProperBRVert V u ε x` with `ip u s` $=\langle u,s\rangle$. The rank $r(s)$ is the cardinality of `V.filter (fun s' => ip u s < ip u s')`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 3, paragraph after Definition 3.1 ("The standard approach to computing an ε-proper best response ..."), p. 7 (PDF p. 9); Kohlberg and Mertens (1986).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem km_properBR {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (hV : V.Nonempty) (u : κ → ℝ)
    (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    IsEpsProperBRVert V u ε
      (∑ s ∈ V, (ε ^ (V.filter (fun s' => ip u s < ip u s')).card /
        ∑ t ∈ V, ε ^ (V.filter (fun s' => ip u t < ip u s')).card) • s) := by sorry

end ProperEqExtensive.Sec3
