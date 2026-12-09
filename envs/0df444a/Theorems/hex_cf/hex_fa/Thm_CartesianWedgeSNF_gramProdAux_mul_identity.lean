-- Prove2me | Theorems.hex_cf.hex_fa.Thm_CartesianWedgeSNF_gramProdAux_mul_identity
-- name    : CartesianWedgeSNF.gramProdAux_mul_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:20:44.511905+00:00
-- url     : https://prove2.me/theorems/cffa72ba-712a-53cf-9595-6bde28143155
-- title:
--   Gram Prod Aux mul identity: Exact lemma: (prod n_t^{n_t}) * prod (N / n_t)^{n_t - 1} = N * prod N^{n_t - 1}
-- statement:
--   Exact lemma: (prod n_t^{n_t}) * prod (N / n_t)^{n_t - 1} = N * prod N^{n_t - 1}
--       when every element divides N and is positive.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianWedgeSNF.gramProdAux_mul_identity` from `src/lean/CartesianWedgeSNFCore.lean` (`ARR-2026-0VV665Y7NH9J9VK6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ..", AIRR.SCIENCE record ARR-2026-0VV665Y7NH9J9VK6, https://airr.science/papers/ARR-2026-0VV665Y7NH9J9VK6/ â€” src/lean/CartesianWedgeSNFCore.lean#L79-L118

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem CartesianWedgeSNF.gramProdAux_mul_identity (N : Nat) :
    ∀ ns : List Nat,
      (∀ x ∈ ns, x ≥ 1 ∧ x ∣ N) ->
      selfPowProd ns * gramProdAux N ns = listProd ns * N ^ (sumMinusOne ns) := by sorry
