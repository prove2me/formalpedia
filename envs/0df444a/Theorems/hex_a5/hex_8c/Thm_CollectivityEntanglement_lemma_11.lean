-- Prove2me | Theorems.hex_a5.hex_8c.Thm_CollectivityEntanglement_lemma_11
-- name    : CollectivityEntanglement.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:29:07.218336+00:00
-- url     : https://prove2.me/theorems/a58cfdab-9dc0-5fb4-8d1c-9552db7921fb
-- title:
--   Lemma 11 — effective interaction = compressed microscopic interaction + one-sided terms
-- statement:
--   Let B = D_{0←s}(v) and Y0 = Y^{(0←s)} = ∪_{w∈Y}D_{0←s}(w). There are an operator L_v supported on v and L_Y supported on Y with H^{(s)}_{v,Y} = (H_{B,Y0})^{[0→s]} + L_v⊗1 + 1_v⊗L_Y (scalars in either summand).
--
--   Differences from the source:
--   - generalization: the MFRG hierarchy of Supplementary Note 4 with reference vectors the top eigenvectors of the stage ground states → any valid hierarchy given as data (exact tilings, cutoffs, unit reference vectors at every stage, coisometries V V† = 1, V†V = Π_{L_j,≤z}); lower-stage reference vectors arbitrary unit vectors; reason: the proof uses only the coisometry relations and that each reference vector is a unit vector (Eqs. (S.237), (S.332)); the paper’s construction is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 11, p. 42 (PDF 57)

import Mathlib
import Definitions.hex_f1.hex_88.Def_CollectivityEntanglement_Hierarchy

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 11 (Supplementary p. 42, PDF 57). Let `B = D_{0←s}(v)` and
`Y₀ = Y^{(0←s)} = ⋃_{w∈Y} D_{0←s}(w)` for `Y ⊆ v^c`. There are an operator `L_v` supported on `v` and an
operator `L_Y` supported on `Y` with `H^{(s)}_{v,Y} = (H_{B,Y₀})^{[0→s]} + L_v ⊗ 1 + 1_v ⊗ L_Y`
(scalars may be put in either summand). -/
theorem lemma_11 (D d : ℕ) (hd : 2 ≤ d) (bc : BC) (ℓΛ : ℕ) (hℓ : 2 ≤ ℓΛ) (H : Hierarchy D ℓΛ d) (hH : H.IsValid)
    (h : TwoLocal (microDims D ℓΛ d)) (hh : h.IsValid) (s : ℕ) (hs : s ≤ H.skel.depth)
    (v : H.skel.Site s) (Y : Finset (H.skel.Site s)) (hvY : v ∉ Y) :
    ∃ Lv LY : Op (H.dims s), IsSupportedOn Lv {v} ∧ IsSupportedOn LY Y ∧
      (H.stageH h s).inter {v} Y =
        H.compress 0 s (h.inter (H.skel.desc 0 s v) (H.skel.descSet 0 s Y)) + Lv + LY := by sorry

end CollectivityEntanglement
