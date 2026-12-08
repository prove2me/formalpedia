-- Prove2me | Theorems.hex_9f.hex_7c.Thm_HarrowThesis_WignerEckart_gz_branching
-- name    : HarrowThesis.WignerEckart.gz_branching
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:17:03.858946+00:00
-- url     : https://prove2.me/theorems/9f7cf2ae-d62e-5706-b22a-5f03785455b3
-- title:
--   Gel'fand–Zetlin branching rule (§7.1.2) — $Q^{d+1}_\lambda\downarrow_{U_d}\cong\bigoplus_{\mu\precsim\lambda}Q^d_\mu$, multiplicity-free
-- statement:
--   Let $\lambda\in\mathbb Z^{d+1}_{++}$ and embed $U_d\subset U_{d+1}$ as $U\mapsto U\oplus I_1$ (Eq. (7.3)). Then the restriction of $Q^{d+1}_\lambda$ to $U_d$ is multiplicity-free and
--   $$Q^{d+1}_\lambda\big\downarrow_{U_d}\;\cong_{U_d}\;\bigoplus_{\mu\in\mathbb Z^d_{++},\ \mu\precsim\lambda}Q^d_\mu,$$
--   each $\mu$ interlacing $\lambda$ ($\lambda_1\ge\mu_1\ge\lambda_2\ge\dots\ge\mu_d\ge\lambda_{d+1}$) occurring exactly once.
--
--   Differences from the source:
--   - encoding: branching U_d → U_{d−1}, d ≥ 1 → branching U_{d+1} → U_d for every d ≥ 0; reason: a shift of index; d + 1 = 1 is the source's bottom step U_1 ⊃ U_0 = {1} of the canonical tower
--   - encoding: "multiplicity-free" and ≅ ⊕_{μ ≾ λ} → a linear isomorphism intertwining the actions from the direct sum indexed by the interlacing shapes (each once); interlacing via row lengths for all row indices; reason: rows beyond the d-th of μ and the (d+1)-th of λ are empty, so the row-length condition for all i is the printed chain; same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Gel'fand–Zetlin branching rule (unnumbered, §7.1.2), p. 141

import Mathlib
import Definitions.hex_1d.hex_70.Def_HarrowThesis_WignerEckart_Basic

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HarrowThesis.WignerEckart

open QAlgorithms.Schur
open scoped DirectSum

/-- Harrow, arXiv:quant-ph/0512255v1, Gel'fand–Zetlin branching rule (unnumbered, §7.1.2,
p. 141). For `λ ∈ ℤ^{d+1}_{++}`, the restriction of `Q^{d+1}_λ` to `U_d ⊂ U_{d+1}`
(embedded as `U ↦ U ⊕ I_1`, Eq. (7.3)) is multiplicity-free:
`Q^{d+1}_λ↓_{U_d} ≅_{U_d} ⨁_{μ ∈ ℤ^d_{++}, μ ≾ λ} Q^d_μ`, each interlacing `μ` occurring once. -/
theorem gz_branching (d n : ℕ) (lam : Partition (d + 1) n) :
    RepIso
      (directSumAction (Vi := fun x : InterlacingShape d lam => ↥(schurModule x.2.val))
        (fun x U => polyRep x.2.val U))
      (restrictedPolyRep lam) := by sorry

end HarrowThesis.WignerEckart
