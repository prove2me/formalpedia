-- Prove2me | Theorems.hex_ce.hex_e6.Thm_QBehNSA_remark_S5
-- name    : QBehNSA.remark_S5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:49.697487+00:00
-- url     : https://prove2.me/theorems/cee6f744-65cc-503d-ab2f-c60bd255a84d
-- title:
--   Remark S5 — behaviors of commuting binary POVMs lie in the projection model $\mathcal C_{qc}$
-- statement:
--   Let $X,Y$ be finite input sets, $\psi$ a unit vector of a complex Hilbert space, $E_i$ ($i\in X$) and $G_j$ ($j\in Y$) positive contractions ($0\le E_i\le I$, $0\le G_j\le I$) with $E_iG_j=G_jE_i$ for all $i,j$ (no same-party commutation). Then the behavior $p(a,b\mid i,j)=\langle\psi,E^a_iG^b_j\psi\rangle$, $E^1_i=E_i$, $E^0_i=I-E_i$, $G^1_j=G_j$, $G^0_j=I-G_j$, belongs to the projection model $\mathcal C_{qc}(X,Y)$: the projection formulation of the commuting model also covers commuting binary POVMs.
--
--   Differences from the source:
--   - reading: Remark S5 (two sentences of commentary, then the claim that the projection formulation covers commuting binary POVMs, with its proof) → the claim: every behavior of cross-commuting binary positive contractions and a unit vector lies in $\mathcal C_{qc}$; reason: the first two sentences state which inclusion the paper uses and assert nothing to prove
--   - encoding: positive contractions $E$ → `E.IsPositive ∧ (1 - E).IsPositive`; reason: $0\le E\le I$ in the operator order
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Remark S5, p. 8

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models

open scoped InnerProductSpace

namespace QBehNSA

/-- **Remark S5 (commuting binary POVMs).** arXiv:2609.18865v1, Remark S5, p. 8. The projection
formulation of the commuting model also covers commuting binary POVMs: if `E_i`, `G_j` are positive
contractions (`0 ≤ E_i ≤ I`, `0 ≤ G_j ≤ I`) on a complex Hilbert space with `E_i G_j = G_j E_i`
for all `i, j` (no same-party commutation), `ψ` is a unit vector and
`p(a,b|i,j) = ⟨ψ, E^a_i G^b_j ψ⟩` with `E^1_i = E_i`, `E^0_i = I − E_i` (likewise `G`), then `p`
belongs to the projection model `C_qc`. Any finite input sets `X`, `Y`. -/
theorem remark_S5 (X Y : Type) [Fintype X] [Fintype Y] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ψ : H) (hψ : ‖ψ‖ = 1)
    (E : X → H →L[ℂ] H) (G : Y → H →L[ℂ] H)
    (hE : ∀ i, (E i).IsPositive ∧ (1 - E i).IsPositive)
    (hG : ∀ j, (G j).IsPositive ∧ (1 - G j).IsPositive)
    (hcomm : ∀ i j, E i * G j = G j * E i) (p : Behavior X Y 2 2)
    (hp : ∀ a b i j, (p (a, b, i, j) : ℂ) = ⟪ψ, (outcomeOp (E i) a * outcomeOp (G j) b) ψ⟫_ℂ) :
    p ∈ Cqc X Y := by sorry

end QBehNSA
