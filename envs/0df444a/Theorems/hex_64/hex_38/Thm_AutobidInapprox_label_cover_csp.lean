-- Prove2me | Theorems.hex_64.hex_38.Thm_AutobidInapprox_label_cover_csp
-- name    : AutobidInapprox.label_cover_csp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:50:51.354049+00:00
-- url     : https://prove2.me/theorems/6438e184-d5c8-5a37-b861-60fdd98dcaa4
-- title:
--   Label cover as the CSP (4): $\sum_e\bigvee_\sigma(z_{u,\sigma}\wedge z_{v,\Pi_e(\sigma)})$ counts satisfied edges
-- statement:
--   This is the reformulation of label cover as the constraint satisfaction problem (4) of the paper.
--
--   Let $(G,\Sigma,\Pi)$ be a label cover instance with left vertices $V_1$, right vertices $V_2$ and edges $E$, edge $e=(u,v)$ carrying the projection $\Pi_e:\Sigma\to\Sigma$. For every vertex $u$ and label $\sigma$ introduce a Boolean variable $z_{u,\sigma}$, subject to the uniqueness constraint that exactly one of $\{z_{u,\sigma}\}_{\sigma\in\Sigma}$ is true. The CSP objective is
--   $$\sum_{(u,v)=e\in E}\ \bigvee_{\sigma\in\Sigma}\bigl(z_{u,\sigma}\wedge z_{v,\Pi_e(\sigma)}\bigr).$$
--
--   1. For every labeling $\ell=(\ell_1,\ell_2)$, the assignment $z_{u,\sigma}=[\ell(u)=\sigma]$ has CSP value equal to the number of edges satisfied by $\ell$, i.e. of edges with $\Pi_e(\ell(u))=\ell(v)$.
--   2. Conversely, every assignment $\boldsymbol z$ satisfying the uniqueness constraint is of this form: there is a labeling $\ell$ with $z_{u,\sigma}\iff\ell(u)=\sigma$ for all $u,\sigma$.
--
--   Hence the optimum of (4) under the uniqueness constraint equals the maximum number of satisfied edge constraints. The reduction of Section 3 encodes $z_{u,\sigma}$ as $\mathbb 1\{m_{u,\sigma}=M\}$, and the soundness analysis (Theorem 3.10) relaxes uniqueness to "at most one" (see `partial_labeling_sound`).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3, CSP (4) with the uniqueness constraint sum_sigma z_{u,sigma} = 1, p. 11 (and footnote 8)

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover

namespace AutobidInapprox

/-- **The CSP reformulation (4) of label cover** (arXiv:2602.09110v1, p. 11). Boolean variables
`z_{u,σ}` subject to the uniqueness constraint (exactly one label per vertex) are the same as
labelings, and the CSP objective `Σ_e ⋁_σ (z_{u,σ} ∧ z_{v,Π_e(σ)})` counts the satisfied edges:
(1) for a labeling `ℓ`, the CSP value of `z_{u,σ} = [ℓ(u) = σ]` is `numSat ℓ`; (2) every `z`
obeying the uniqueness constraint arises this way from some labeling. -/
theorem label_cover_csp (L : LabelCover) :
    (∀ (ℓ₁ : Fin L.a → Fin L.s) (ℓ₂ : Fin L.b → Fin L.s),
      (Finset.univ.filter (fun e => ∃ σ, ℓ₁ (L.edge e).1 = σ ∧
        ℓ₂ (L.edge e).2 = L.proj e σ)).card = L.numSat ℓ₁ ℓ₂) ∧
    (∀ (z₁ : Fin L.a → Fin L.s → Prop) (z₂ : Fin L.b → Fin L.s → Prop),
      (∀ u, ∃! σ, z₁ u σ) → (∀ v, ∃! σ, z₂ v σ) →
      ∃ (ℓ₁ : Fin L.a → Fin L.s) (ℓ₂ : Fin L.b → Fin L.s),
        (∀ u σ, z₁ u σ ↔ ℓ₁ u = σ) ∧ (∀ v σ, z₂ v σ ↔ ℓ₂ v = σ)) := by sorry

end AutobidInapprox
