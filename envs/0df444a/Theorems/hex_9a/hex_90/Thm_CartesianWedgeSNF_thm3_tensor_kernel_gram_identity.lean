-- Prove2me | Theorems.hex_9a.hex_90.Thm_CartesianWedgeSNF_thm3_tensor_kernel_gram_identity
-- name    : CartesianWedgeSNF.thm3_tensor_kernel_gram_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:21:32.146895+00:00
-- url     : https://prove2.me/theorems/9a908a04-f705-537d-aae6-43ecb03af63a
-- title:
--   Thm3 tensor kernel gram identity: Theorem 3: Universal Tensor-Kernel Gram Determinant Identity
-- statement:
--   Theorem 3: Universal Tensor-Kernel Gram Determinant Identity
--       (prod n_t^{n_t}) * prod (N / n_t)^{n_t - 1} = N^{1 + sum(n_t - 1)},
--       proving selfPowProd ns | N^R and the division-free integer formula for det(G_K).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianWedgeSNF.thm3_tensor_kernel_gram_identity` from `src/lean/CartesianWedgeSNFCore.lean` (`ARR-2026-0VV665Y7NH9J9VK6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ..", AIRR.SCIENCE record ARR-2026-0VV665Y7NH9J9VK6, https://airr.science/papers/ARR-2026-0VV665Y7NH9J9VK6/ â€” src/lean/CartesianWedgeSNFCore.lean#L131-L144

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem CartesianWedgeSNF.thm3_tensor_kernel_gram_identity (ns : List Nat) (hpos : ∀ x ∈ ns, x ≥ 1) :
    let N := listProd ns
    let R := 1 + sumMinusOne ns
    selfPowProd ns * gramProdAux N ns = N ^ R := by sorry
