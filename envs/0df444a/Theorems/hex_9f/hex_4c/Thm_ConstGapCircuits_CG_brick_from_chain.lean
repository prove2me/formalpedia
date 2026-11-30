-- Prove2me | Theorems.hex_9f.hex_4c.Thm_ConstGapCircuits_CG_brick_from_chain
-- name    : ConstGapCircuits.CG.brick_from_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:34.042997+00:00
-- url     : https://prove2.me/theorems/9f4cdd95-9dad-5e0c-bc7f-906de0061252
-- title:
--   Brickwork product from a chain average
-- statement:
--   Let $G$ be a compact group, $n\ge2$, and $H_1,\dots,H_{n-1}$ closed subgroups such that $H_i$ and $H_j$ commute element-wise whenever $|i-j|\ge2$. Let $\rho$ be a continuous unitary representation, $\Pi_j=\Pi(\rho|H_j)$ and $\Pi=\Pi(\rho|G)$. If for some $c\ge0$
--
--   $$\Big\|\frac1{n-1}\sum_{j=1}^{n-1}\Pi_j-\Pi\Big\|\le1-c,$$
--
--   then the depth-two brickwork product (odd bonds first, then even bonds, as in the definition of the brickwork circuit) satisfies
--
--   $$\Big\|\mathbb E_{U\sim\nu_{\mathrm{brick}}}\rho(U)-\Pi\Big\|\le1-\tfrac14\min\Big(1,\tfrac{n-1}{4}c\Big).$$
--
--   This is the application of Lemma 1.24 with $L=n-1$ subgroups and $\ell=2$ that the source uses in the proofs of Theorems 2.14 and 4.18.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), proofs of Theorem 2.14 and Theorem 4.18 (Lemma 1.24 with L=n-1, l=2)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.brick_from_chain {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (n : ℕ) (hn : 2 ≤ n) (H : Fin (n - 1) → ClosedSubgroup G)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → ∀ a ∈ H i, ∀ b ∈ H j, a * b = b * a)
    (ρ : UnitaryRep G) (c : ℝ) (hc : 0 ≤ c)
    (hchain : opNorm (((n - 1 : ℕ) : ℂ)⁻¹ • ∑ j, subgroupProjector (H j) ρ - invariantProjector ρ) ≤ 1 - c) :
    opNorm (moment (brickwork n (fun j => haarOn (H j))) ρ - invariantProjector ρ) ≤
      1 - (1 / 4) * min 1 (((n - 1 : ℕ) : ℝ) / 4 * c) := by sorry

end ConstGapCircuits
