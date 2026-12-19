-- Prove2me | Theorems.hex_8d.hex_f6.Thm_P06_AffineNormSeparator
-- name    : P06_AffineNormSeparator
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:44:17.563067+00:00
-- url     : https://prove2.me/theorems/8df6f80b-a6ee-59e4-b843-3ad00adeb61f
-- title:
--   An affine separator yields an ordinary source-linear polynomial certificate
-- statement:
--   Let K be any field, including F₂, and E any K-vector space. Let H = Σ_i α_i F_i be a mixture of m ordinary multivariate polynomials over K with weights in E. For every finite presentation H = c + Σ_j a_j G_j with G_j over K and c outside the K-span of the a_j, there is a K-linear form ℓ on E killing each a_j and sending c to 1. Then Σ_i ℓ(α_i) F_i = 1 as a polynomial identity. A formula with exactly 4m+1 nodes realizes Σ_i ℓ(α_i) Y_i on every polynomial input Y, hence gives 0 at zero and 1 at F. Furthermore, H admits such a presentation if and only if its constant vector lies outside the span of all its nonconstant coefficient vectors, equivalently if and only if some linear form sends H coefficientwise to the constant polynomial 1.
-- source:
--   New Lean formalization of the first two proof paragraphs of audit P06:v3:20261218T040545Z:01 (2026-12-18, parent 2a56be8c7443b0009d9d2a05c989edd63b0ad93d; c6f91735.json SHA-256 3eaa91825b06598d3b04c9241003a0fc8838d391564b044fe5ef81df54876f58). The audit cites P06-02 event 20261218T040321Z.json at 410edc0d5e98f3a092577da5f2ace44f3947a02d. The general-field formulation and explicit formula-tree count are supplied here.

import Definitions.hex_b6.hex_cd.Def_P06_AffineNormSeparatorModel

theorem P06_AffineNormSeparator : AffineNorm.Statement := by sorry
