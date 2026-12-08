-- Prove2me | Theorems.hex_c2.hex_8f.Thm_CollectivityEntanglement_lemma_16
-- name    : CollectivityEntanglement.lemma_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:44.238483+00:00
-- url     : https://prove2.me/theorems/c28f72bc-cf96-5c74-bfe3-0ed82b76518c
-- title:
--   Lemma 16 — entropy of any vector in the retained range P_{0→t}
-- statement:
--   Fix 0 ≤ t ≤ s_fin. For 0 ≤ s ≤ t let y_s := ½[n^{(s)}]^{−2β}, ω_s := log(2d^{(s)}[n^{(s)}]^{2β}), W_t := max_{s≤t}ω_s, B_t := (2z)^tW_t. Then every normalized pure |ψ⟩ ∈ Ran P_{0→t} satisfies S_A(|ψ⟩) ≤ (B_t + 2y_t)n^{(t)} + 2Σ_{s=0}^{t−1}(2B_t(q_{s,*} + ϵ_s) + y_s)b_{s+1}|C_{s+1}(A)|; the estimate is uniform over the state at scale t.
--
--   Differences from the source:
--   - generalization: the closed hierarchy of Supplementary Note 8 with fixed cutoff z ≥ 1 and the child bound (S.566) with q_{s,*} + ϵ_s → any valid hierarchy with z_s = z ≥ 1 (s ≤ t) whose reference vectors satisfy the child bound ⟨…⟩ ≤ 2x_s for arbitrary x_s ≥ 0 (s < t); conclusion with x_s in place of q_{s,*} + ϵ_s; reason: the proof uses only (S.566) for s < t (p. 61); the closed hierarchy with x_s = q_{s,*} + ϵ_s is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
--   - encoding: W_t := max_{s≤t} ω_s, b_{s+1}, |C_{s+1}(A)| → finite maximum (sup′) over s ≤ t; b_{s+1} = ℓ_{s+1}^D; crossing sites of the skeleton; reason: same values
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 16, p. 61 (PDF 76)

import Mathlib
import Definitions.hex_89.hex_f5.Def_CollectivityEntanglement_Induction

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 16 (Supplementary p. 61, PDF 76). Fix `0 ≤ t ≤ s_fin` and the constant cutoff `z ≥ 1`.
For `0 ≤ s ≤ t` let `y_s := ½[n^{(s)}]^{−2β}`, `ω_s := log(2d^{(s)}[n^{(s)}]^{2β})`, `W_t := max_{s≤t}ω_s`,
`B_t := (2z)^tW_t`. If every child of every stage-`(s+1)` reference vector satisfies the bound (S.566)
`⟨0_j^{(s+1)}|V_{s+1,j}Q_i^{(s)}V_{s+1,j}†|0_j^{(s+1)}⟩ ≤ 2x_s` for `s < t` (in the closed hierarchy
`x_s = q_{s,*} + ϵ_s`), then every normalized `|ψ⟩ ∈ Ran P_{0→t}` satisfies
`S_A(|ψ⟩) ≤ (B_t + 2y_t)n^{(t)} + 2Σ_{s=0}^{t−1}(2B_tx_s + y_s)b_{s+1}|C_{s+1}(A)|`, uniformly in the state. -/
theorem lemma_16 (D ℓΛ d : ℕ) (α : ℝ) (hD : 1 ≤ D) (hαlow : (D : ℝ) / 2 < α)
    (hαup : α < (D + 1) / 2) (hd : 2 ≤ d) (H : Hierarchy D ℓΛ d) (hH : H.IsValid) (z : ℕ)
    (hz : 1 ≤ z) (t : ℕ) (ht : t ≤ H.skel.depth) (hzt : ∀ s, 1 ≤ s → s ≤ t → H.skel.z s = z)
    (x : ℕ → ℝ) (hx : ∀ s, 0 ≤ x s)
    (hchild : ∀ s, s < t → ∀ (j : H.skel.Site (s + 1)) (i : H.skel.Site s)
      (hi : i ∈ H.skel.blockSet s j), (expect (H.V s j * Qproj (ι := ↥(H.skel.blockSet s j)) (dims := fun i => H.dims s i) (fun i => H.ref s i) ⟨i, hi⟩ * (H.V s j)ᴴ) (H.ref (s + 1) j)).re ≤ 2 * x s)
    (A : Finset (H.skel.Site 0)) (ψ : Vec (H.dims 0)) (hψ : vnorm ψ = 1)
    (hran : H.Pto 0 t *ᵥ ψ = ψ) :
    let y : ℕ → ℝ := fun s => (1 / 2) * (H.skel.nS s : ℝ) ^ (-(2 * beta D α))
    let ω : ℕ → ℝ := fun s => Real.log (2 * H.dMax s * (H.skel.nS s : ℝ) ^ (2 * beta D α))
    let W : ℝ := (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one ω
    let B : ℝ := (2 * z : ℝ) ^ t * W
    entEntropy ψ A ≤ (B + 2 * y t) * H.skel.nS t +
      2 * ∑ s ∈ Finset.range t, (2 * B * x s + y s) * ((H.skel.ell (s + 1) ^ D : ℕ) : ℝ) *
        (H.skel.crossing (s + 1) A).card := by sorry

end CollectivityEntanglement
