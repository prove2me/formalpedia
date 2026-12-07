-- Prove2me | Theorems.hex_9c.hex_ad.Thm_FoxmanQFT_theorem_4_17
-- name    : FoxmanQFT.theorem_4_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:00.678955+00:00
-- url     : https://prove2.me/theorems/9cada5be-94b0-52e5-babd-abffe446ee0c
-- title:
--   Theorem 4.17 — irreps vanish below their number of boxes
-- statement:
--   Let $A\in\{P_n(d),P_{n-1/2}(d),B_n(d),B_{r,s}(d)\}$ with $d$ in the semisimple range and irreps labelled as in Theorems 4.12–4.15. For every irrep $\lambda\in\widehat A$ and every diagram $D\in\mathcal D(A)$ with $\mathrm{pn}(D)<|\lambda|$,
--   $$\lambda(D)=0 .$$
--   For $P_{n-1/2}(d)$ the propagating number omits the block of $n,n'$. The theorem localizes $\widetilde{\mathrm{FT}}_A|D\rangle$ on the irreps with at most $\mathrm{pn}(D)$ boxes (Theorem 4.26).
--
--   **Formalization Note** The irreps are written in a subalgebra adapted basis carrying the labels; vanishing does not depend on the basis.
--
--   Differences from the source:
--   - reading: irreps labelled by the Young diagrams of Theorems 4.12–4.15 → irreps of a subalgebra adapted basis (GTSystem) whose labels satisfy the branching rules of Theorem 5.2 and the pins `PartitionPin`/`BrauerPin`/`WalledPin`; reason: branching determines every label except at the first levels with two one-dimensional irreps restricting to the same irrep; the pins fix those by the generator values of the paper (Example 3.2, (D.47), Δ = ±1 in (D.2))
--   - encoding: P_{n−1/2}(d) with the propagating number omitting the block of n, n′ (p. 23) → level 2n − 1 of the chain (5.23) inside n columns (= halfSet n) and pnHalf D = pn D − 1; reason: the block of n, n′ is always propagating
--   - encoding: B_{r,s}(d), n = r + s → r ≤ s; reason: the paper's own WLOG for the chain (5.24), p. 35
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Theorem 4.17, p. 26

import Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis

namespace FoxmanQFT

open SemisimpleQFT

/-- Theorem 4.17 (arXiv:2605.05337v2, p. 26): for `A ∈ {P_n(d), P_{n-1/2}(d), B_n(d), B_{r,s}(d)}`
(with `d` in the semisimple range), every irrep `λ ∈ Â` (Young-diagram labels of
Theorems 4.12–4.15) and every diagram `D ∈ D(A)` with `pn(D) < |λ|`, `λ(D) = 0`. The irreps are
written in a subalgebra adapted basis of the chain of Section 5.3 carrying the paper's labels;
`λ(D)_{PQ}` is the entry for two Bratteli paths `P, Q` ending at `λ`. -/
theorem theorem_4_17 :
    (∀ (n d : ℕ), 2 * n < d + 2 →
      ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), PartitionPin G →
        ∀ (D : partitionLevel n (2 * n)) (P Q : (partitionBratteli n).Path (2 * n)),
          P.last = Q.last → pn D.1 < P.last.size → repAt G (2 * n) le_rfl D P Q = 0) ∧
    (∀ (n d : ℕ), 0 < n → 2 * n < d + 2 →
      ∀ G : ChainGT (2 * n - 1) (partitionLevel n) d (partitionBratteli n), PartitionPin G →
        ∀ (D : partitionLevel n (2 * n - 1)) (P Q : (partitionBratteli n).Path (2 * n - 1)),
          P.last = Q.last → pnHalf D.1 < P.last.size →
            repAt G (2 * n - 1) le_rfl D P Q = 0) ∧
    (∀ (n d : ℕ), n < d →
      ∀ G : ChainGT n (brauerLevel n) d (brauerBratteli n), BrauerPin G →
        ∀ (D : brauerLevel n n) (P Q : (brauerBratteli n).Path n),
          P.last = Q.last → pn D.1 < P.last.size → repAt G n le_rfl D P Q = 0) ∧
    (∀ (r s d : ℕ), r ≤ s → r + s < d + 2 →
      ∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)), WalledPin G →
        ∀ (D : walledLevel r (r + s) (r + s)) (P Q : (walledBratteli r (r + s)).Path (r + s)),
          P.last = Q.last → pn D.1 < pairSize P.last →
            repAt G (r + s) le_rfl D P Q = 0) := by sorry

end FoxmanQFT
