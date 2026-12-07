-- Prove2me | Theorems.hex_5a.hex_12.Thm_FoxmanQFT_theorem_4_26
-- name    : FoxmanQFT.theorem_4_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:58.419398+00:00
-- url     : https://prove2.me/theorems/5a120dea-87dd-5697-9883-c38de25f5a97
-- title:
--   Theorem 4.26 — $\widetilde{\mathrm{FT}}_A|D\rangle$ concentrates on $|\lambda|=\mathrm{pn}(D)$
-- statement:
--   There are absolute constants $C,k$ such that the following holds. Let $A\in\{P_n(d),P_{n-1/2}(d),B_n(d),B_{r,s}(d)\}$ (d in the semisimple range) be $\delta$-nice, $\delta\le1/2$, for a Fourier basis whose irreps carry the labels of Theorems 4.12–4.15. Let $a=d^{(n-\mathrm{cc}(D))/2}D\in\mathcal B(A)$, $|\tilde a\rangle=\widetilde{\mathrm{FT}}_A|a\rangle$, and let $\Pi_r$ project onto the span of $\{|\lambda,i,j\rangle:|\lambda|=r\}$. If $D$ has propagating number $r$, then
--   $$\big|\langle\tilde a|\Pi_r|\tilde a\rangle_0-\langle\tilde a,\tilde a\rangle_0\big|\le C\,|A|^k\,\delta .\qquad\text{(4.24)}$$
--
--   **Formalization Note** The labels of an arbitrary Fourier basis are transported from a labelled adapted basis: isomorphic irreps (equal characters) carry the same label.
--
--   Differences from the source:
--   - reading: O(poly(|A|)·x) → C·|A|^k·x with absolute C, k quantified before n, r, s, d, ε; reason: explicit constants, uniform over the families as the paper's O(·) is
--   - reading: δ-nice (Definition 3.3) → δ-nice with δ ≤ 1/2; reason: the standing assumption of Section 3.1 (p. 20)
--   - reading: irreps labelled by the Young diagrams of Theorems 4.12–4.15 → irreps of a subalgebra adapted basis (GTSystem) whose labels satisfy the branching rules of Theorem 5.2 and the pins `PartitionPin`/`BrauerPin`/`WalledPin`; reason: branching determines every label except at the first levels with two one-dimensional irreps restricting to the same irrep; the pins fix those by the generator values of the paper (Example 3.2, (D.47), Δ = ±1 in (D.2))
--   - encoding: P_{n−1/2}(d) with the propagating number omitting the block of n, n′ (p. 23) → level 2n − 1 of the chain (5.23) inside n columns (= halfSet n) and pnHalf D = pn D − 1; reason: the block of n, n′ is always propagating
--   - encoding: B_{r,s}(d), n = r + s → r ≤ s; reason: the paper's own WLOG for the chain (5.24), p. 35
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Theorem 4.26, p. 30

import Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis

namespace FoxmanQFT

open SemisimpleQFT

/-- Theorem 4.26 (arXiv:2605.05337v2, p. 30). There are absolute constants `C, k` such that: let
`A ∈ {P_n(d), P_{n-1/2}(d), B_n(d), B_{r,s}(d)}` (with `d` in the semisimple range) be `δ`-nice
(`δ ≤ 1/2`, the standing assumption of Section 3.1) for a Fourier basis whose irreps carry the
labels of Theorems 4.12–4.15 (transported from a labelled subalgebra adapted basis: isomorphic
irreps get the same label). For the scaled diagram `a = d^{(n - cc(D))/2} D ∈ B(A)` of a diagram
`D` with propagating number `r` and `|ã⟩ = F̃T_A|a⟩`, with `Π_r` the projection onto the span of the
states `|λ, i, j⟩` with `|λ| = r`,
`|⟨ã|Π_r|ã⟩₀ - ⟨ã, ã⟩₀| ≤ C |A|^k δ` (4.24). For `P_{n-1/2}(d)` the propagating number omits the
block of `n, n'`. -/
theorem theorem_4_26 :
    ∃ (C : ℝ) (k : ℕ),
      (∀ (n d : ℕ), 2 * n < d + 2 →
        ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), PartitionPin G →
        ∀ (Λ J : Type) [Fintype J] [DecidableEq J]
          (F : FourierData (diagramAlgebra (partitionLevel n (2 * n)) d) Λ J) (size : Λ → ℕ),
          LabelsFrom F size G.top (fun v => v.1.size) →
          ∀ δ : ℝ, δ ≤ 1 / 2 → F.IsNice (diagBasis (partitionLevel n (2 * n)) d) δ →
            ∀ D : partitionLevel n (2 * n), concDefectAt F size (pn D.1) D ≤
              C * (Nat.card (partitionLevel n (2 * n)) : ℝ) ^ k * δ) ∧
      (∀ (n d : ℕ), 0 < n → 2 * n < d + 2 →
        ∀ G : ChainGT (2 * n - 1) (partitionLevel n) d (partitionBratteli n), PartitionPin G →
        ∀ (Λ J : Type) [Fintype J] [DecidableEq J]
          (F : FourierData (diagramAlgebra (partitionLevel n (2 * n - 1)) d) Λ J) (size : Λ → ℕ),
          LabelsFrom F size G.top (fun v => v.1.size) →
          ∀ δ : ℝ, δ ≤ 1 / 2 → F.IsNice (diagBasis (partitionLevel n (2 * n - 1)) d) δ →
            ∀ D : partitionLevel n (2 * n - 1), concDefectAt F size (pnHalf D.1) D ≤
              C * (Nat.card (partitionLevel n (2 * n - 1)) : ℝ) ^ k * δ) ∧
      (∀ (n d : ℕ), n < d →
        ∀ G : ChainGT n (brauerLevel n) d (brauerBratteli n), BrauerPin G →
        ∀ (Λ J : Type) [Fintype J] [DecidableEq J]
          (F : FourierData (diagramAlgebra (brauerLevel n n) d) Λ J) (size : Λ → ℕ),
          LabelsFrom F size G.top (fun v => v.1.size) →
          ∀ δ : ℝ, δ ≤ 1 / 2 → F.IsNice (diagBasis (brauerLevel n n) d) δ →
            ∀ D : brauerLevel n n, concDefectAt F size (pn D.1) D ≤
              C * (Nat.card (brauerLevel n n) : ℝ) ^ k * δ) ∧
      (∀ (r s d : ℕ), r ≤ s → r + s < d + 2 →
        ∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)), WalledPin G →
        ∀ (Λ J : Type) [Fintype J] [DecidableEq J]
          (F : FourierData (diagramAlgebra (walledLevel r (r + s) (r + s)) d) Λ J) (size : Λ → ℕ),
          LabelsFrom F size G.top (fun v => pairSize v.1) →
          ∀ δ : ℝ, δ ≤ 1 / 2 → F.IsNice (diagBasis (walledLevel r (r + s) (r + s)) d) δ →
            ∀ D : walledLevel r (r + s) (r + s), concDefectAt F size (pn D.1) D ≤
              C * (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) ^ k * δ) := by sorry

end FoxmanQFT
