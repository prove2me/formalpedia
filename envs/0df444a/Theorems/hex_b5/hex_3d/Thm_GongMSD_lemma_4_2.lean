-- Prove2me | Theorems.hex_b5.hex_3d.Thm_GongMSD_lemma_4_2
-- name    : GongMSD.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:37.040753+00:00
-- url     : https://prove2.me/theorems/b53de013-e0cc-5b3c-9995-596edb68c00f
-- title:
--   Lemma 4.2 — twisted three-orthogonality w.r.t. $(\Gamma,\tau)$ makes physical $U_7^{\beta\Gamma}$ implement logical $U_7^{\beta\tau}$
-- statement:
--   Let $G$ be a matrix over $\mathbb F_{2^s}$ with rows $g_1,\dots,g_m$, the first $k$ logical, and let $\Gamma,\tau$ satisfy Eq. (42): $\sum_i\Gamma_ig_{ai}^4g_{bi}^2g_{ci}=\tau_a$ if $1\le a=b=c\le k$ and $0$ otherwise. Then for every $\beta$ and $u$, the physical gate $\bigotimes_iU_7^{\beta\Gamma_i}$ maps the code state $|\bar u\rangle$ to $(-1)^{\mathrm{tr}(\beta\sum_{a\le k}\tau_au_a^7)}|\bar u\rangle$, i.e. implements the logical $\bigotimes_{a\le k}U_7^{\beta\tau_a}$.
--
--   Differences from the source:
--   - generalization: a quantum code over $\mathbb F_8$ → every $\mathbb F_{2^s}$ and every matrix $G$ (no full-rank requirement); reason: $(\sum x)^7=(\sum x)^4(\sum x)^2(\sum x)$ in characteristic 2, so the proof works over any $\mathbb F_{2^s}$; the identity on code states does not use full rank; specializes to $s=3$
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Lemma 4.2, p. 27

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Lemma 4.2** (arXiv:2608.09727v1, p. 27; stated over every `F_{2^s}`). If `G` satisfies the
twisted three-orthogonality Eq. (42) w.r.t. `(Γ, τ)`, then for every `β` the physical gate
`⊗_i U_7^{βΓ_i}` maps every code state `|ū⟩` to `(-1)^{tr(β Σ_{a<k} τ_a u_a^7)}|ū⟩`, i.e. implements
the logical `⊗_a U_7^{βτ_a}`. -/
theorem lemma_4_2 (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : Fin m → ι → BinField s) (k : ℕ) (Γ : ι → BinField s) (τ : Fin m → BinField s)
    (h42 : TwistedTriorth Γ τ G k) (β : BinField s) (u : Fin m → BinField s) :
    transversalDiag (fun i γ => sgn (tr (β * Γ i * γ ^ 7))) *ᵥ codeState G k u =
      sgn (tr (β * ∑ a : Fin m, if a.val < k then τ a * u a ^ 7 else 0)) • codeState G k u := by sorry

end GongMSD
