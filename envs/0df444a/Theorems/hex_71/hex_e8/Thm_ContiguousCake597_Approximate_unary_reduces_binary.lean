-- Prove2me | Theorems.hex_71.hex_e8.Thm_ContiguousCake597_Approximate_unary_reduces_binary
-- name    : ContiguousCake597.Approximate.unary_reduces_binary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:38:38.276929+00:00
-- url     : https://prove2.me/theorems/71e8110e-6bfc-58cf-b275-a721ebe2d994
-- title:
--   Unary precision reduces to binary precision
-- statement:
--   For both density classes $r\in\{\text{general},\text{restricted}\}$, the cake-cutting search problem with unary precision reduces to the one with binary precision:
--   $$\mathcal C_{\mathrm{unary},r}\ \le_p\ \mathcal C_{\mathrm{binary},r}.$$
--
--   The instance map keeps the cake data and rewrites the precision $\varepsilon=p/q$ from unary to binary (this shortens the code), and answers are mapped identically. The paper states this transfer right after Theorem 1: "hardness for unary $\varepsilon$ implies hardness for binary $\varepsilon$".
--
--   **Formalization Note** Search reductions are `CardinalMatching.SearchReduces` with polynomial-time maps on Cook's Turing machines.
-- source:
--   Kawase, Roy, Sanpui, PPAD-Completeness of Contiguous Envy-Free Cake Cutting with Additive Valuations, STOC 2027 submission #597 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/597.pdf, remark after Theorem 1, printed p.1 ("hardness for unary ε implies hardness for binary ε")

import Definitions.hex_5d.hex_35.Def_ContiguousCake597_Approximate_Search

namespace ContiguousCake597.Approximate

theorem unary_reduces_binary (restricted : Bool) :
    CardinalMatching.SearchReduces (CakeProblem .unary restricted)
      (CakeProblem .binary restricted) := by sorry

end ContiguousCake597.Approximate
