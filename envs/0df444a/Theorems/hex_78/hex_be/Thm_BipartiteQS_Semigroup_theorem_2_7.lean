-- Prove2me | Theorems.hex_78.hex_be.Thm_BipartiteQS_Semigroup_theorem_2_7
-- name    : BipartiteQS.Semigroup.theorem_2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:33.826602+00:00
-- url     : https://prove2.me/theorems/78bea8b1-af2c-5b76-b71f-5d7c8d3db38a
-- title:
--   Theorem 2.7 (Semigroup Property) — nonzero $c^\lambda_{\mu\nu}$ and nonzero $g_{\mu\nu\lambda}$ are closed under row-wise addition
-- statement:
--   The set of triples $(\mu,\nu,\lambda)$ with nonzero Littlewood–Richardson coefficient $c^\lambda_{\mu\nu}$, and the set with nonzero Kronecker coefficient $g_{\mu\nu\lambda}$, form semigroups under row-wise addition:
--
--   1. (Littlewood–Richardson) For $\mu\vdash(k_1,d)$, $\nu\vdash(k_2,d)$, $\lambda\vdash(k_1+k_2,d)$ and $\mu'\vdash(k_1',d)$, $\nu'\vdash(k_2',d)$, $\lambda'\vdash(k_1'+k_2',d)$: if $c^\lambda_{\mu\nu}\ne0$ and $c^{\lambda'}_{\mu'\nu'}\ne0$, then $c^{\lambda+\lambda'}_{\mu+\mu',\nu+\nu'}\ne0$.
--   2. (Kronecker) For $\mu,\nu,\lambda\vdash k$ and $\mu',\nu',\lambda'\vdash k'$, where $\mu,\mu'$ have at most $r_1$ rows, $\nu,\nu'$ at most $r_2$ rows and $\lambda,\lambda'$ at most $r_3$ rows: if $g_{\mu\nu\lambda}\ne0$ and $g_{\mu'\nu'\lambda'}\ne0$, then $g_{\mu+\mu',\nu+\nu',\lambda+\lambda'}\ne0$.
--
--   Differences from the source:
--   - encoding: c^λ_{µν} defined as the U(d) multiplicity (2.10) → c^λ_{µν} as the multiplicity of V_µ ⊠ V_ν in V_λ ↓ S_{k₁} × S_{k₂} (2.11), computed as a dimension of hom_G (Theorem 2.6); reason: the thesis derives (2.11) from (2.10) for µ ⊢ (k₁, d), ν ⊢ (k₂, d), λ ⊢ (k₁+k₂, d) by Schur–Weyl duality (2.12)–(2.14), p. 38, so the coefficients agree on the stated domain
--   - encoding: g_{µνλ} defined by the SU(m) × SU(n) ⊂ SU(mn) multiplicity (2.2) → g_{µνλ} as the multiplicity of V_λ in V_µ ⊗ V_ν (2.8), computed as dim hom_{S_k}(V_µ ⊗ V_ν, V_λ); reason: the thesis proves (2.2) ⇔ (2.8) by (2.3)–(2.8), pp. 36–37, and states that g is 'not only' the first multiplicity 'but also' the second
--   - generalization: µ ⊢ (k, m), ν ⊢ (k, n), λ ⊢ (k, mn) → µ, ν, λ with arbitrary row bounds r₁, r₂, r₃; reason: the symmetric-group coefficient does not depend on the row bounds; taking r₁ = m, r₂ = n, r₃ = mn gives the thesis's statement
--   - encoding: Young diagrams added row-wise; λ + λ' ⊢ (k₁+k₂)+(k₁'+k₂') → frames as nonincreasing ℕ-vectors with a fixed number of (possibly zero) rows; λ + λ' recast as a frame of (k₁+k₁')+(k₂+k₂') boxes; reason: the same diagram; Lean indexes the LR coefficient by the box counts of µ and ν
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.7, p. 39

import Mathlib
import Definitions.hex_86.hex_cb.Def_BipartiteQS_Semigroup_Coefficients

set_option autoImplicit false

namespace BipartiteQS.Semigroup

/-- **Theorem 2.7 (Semigroup Property)** (p. 39). The triples `(µ, ν, λ)` with nonzero
Littlewood–Richardson coefficient `c^λ_{µν}`, and those with nonzero Kronecker coefficient
`g_{µνλ}`, are closed under row-wise addition:
* (LR) for `µ ⊢ (k₁, d)`, `ν ⊢ (k₂, d)`, `λ ⊢ (k₁ + k₂, d)` and `µ' ⊢ (k₁', d)`, `ν' ⊢ (k₂', d)`,
  `λ' ⊢ (k₁' + k₂', d)`: `c^λ_{µν} ≠ 0` and `c^{λ'}_{µ'ν'} ≠ 0` imply
  `c^{λ+λ'}_{µ+µ',ν+ν'} ≠ 0`;
* (Kronecker) for `µ, µ'` with at most `r₁` rows, `ν, ν'` with at most `r₂` rows and `λ, λ'`
  with at most `r₃` rows, `µ, ν, λ ⊢ k` and `µ', ν', λ' ⊢ k'`: `g_{µνλ} ≠ 0` and
  `g_{µ'ν'λ'} ≠ 0` imply `g_{µ+µ',ν+ν',λ+λ'} ≠ 0`. -/
theorem theorem_2_7 :
    (∀ (d k₁ k₂ k₁' k₂' : ℕ) (mu : Frame k₁ d) (nu : Frame k₂ d) (la : Frame (k₁ + k₂) d)
        (mu' : Frame k₁' d) (nu' : Frame k₂' d) (la' : Frame (k₁' + k₂') d),
        lrCoeff mu nu la ≠ 0 → lrCoeff mu' nu' la' ≠ 0 →
          lrCoeff (mu.add mu') (nu.add nu') ((la.add la').cast (by omega)) ≠ 0) ∧
      (∀ (r₁ r₂ r₃ k k' : ℕ) (mu : Frame k r₁) (nu : Frame k r₂) (la : Frame k r₃)
        (mu' : Frame k' r₁) (nu' : Frame k' r₂) (la' : Frame k' r₃),
        kron mu nu la ≠ 0 → kron mu' nu' la' ≠ 0 →
          kron (mu.add mu') (nu.add nu') (la.add la') ≠ 0) := by sorry

end BipartiteQS.Semigroup
