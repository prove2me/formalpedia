-- Prove2me | Theorems.hex_c7.hex_d8.Thm_FoxmanQFT_eq_6_38
-- name    : FoxmanQFT.eq_6_38
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:00.820488+00:00
-- url     : https://prove2.me/theorems/c7d8c643-4619-5db0-80f6-e8ee557ecc46
-- title:
--   Eq. (6.38) — the weights $r_{\rho,\sigma}$ sum to one
-- statement:
--   Let $C\subseteq A$ be consecutive members of a chain of Section 5.3 (d in the semisimple range, paper's basis) and $\sigma\in\widehat C$ with $m_\sigma>0$. With the weights $r_{\rho,\sigma}$ of (6.37),
--   $$\sum_{\rho:\,\sigma\in\mathrm{Res}(\rho)}r_{\rho,\sigma}=1 .$$
--   The weights are the squared amplitudes of the isometric embedding $\tilde{\mathcal E}$ (6.43).
--
--   Differences from the source:
--   - encoding: r_{ρ,σ} = m_ρ/(d m_σ) (B_n, B_{r,s}, P_{n−1/2}) or m_ρ/m_σ (P_n), each m on the algebra's own tensor space → m^{(n)}_ρ/m^{(n)}_σ, both multiplicities in the common Schur representation on (ℂ^d)^{⊗n}; reason: adding a strand multiplies a multiplicity by d, so the two ratios agree
--   - generalization: A one of the four algebras and C the next smaller member → every pair of consecutive levels of the chains inside n columns; reason: each such pair is (an embedded copy of) a pair of the paper's kind; specializes to the top pair
--   - encoding: r_{ρ,σ} with m_σ in a denominator → m_σ > 0; reason: r is undefined otherwise
--   - generalization: B_{r,s}(d) in the paper's orthogonal form along (5.24), with the matrix entries (D.12)–(D.15) → every orthogonal-form adapted basis along (5.24) with the labels of Thm 4.15 (`IsWalledOrthoBasis`), no sign condition; reason: the statement does not depend on the phase of a path vector, and the paper's walled basis, whatever its phases, is one such basis (Appendix D.2, p. 60, does not fix the phases along (5.24))
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Eq. (6.38), p. 44

import Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis

namespace FoxmanQFT

open SemisimpleQFT

open Classical in
/-- Eq. (6.38) (arXiv:2605.05337v2, p. 44): for consecutive members `C ⊆ A` of the chains of
Section 5.3 (`C` at level `t`, `A` at level `t + 1`; `d` in the semisimple range) and an irrep
`σ ∈ Ĉ` with `m_σ > 0`, the weights `r_{ρ,σ}` of (6.37) sum to one over the irreps `ρ ∈ Â` with
`σ ∈ Res(ρ)` (the edges `σ → ρ` of the Bratteli diagram): `Σ_ρ r_{ρ,σ} = 1`. All members of a chain
act on the same `(ℂ^d)^{⊗ n}` (missing columns are vertical strands), so the multiplicities
`m^{(n)}` are those of this common Schur representation and `r_{ρ,σ} = m^{(n)}_ρ / m^{(n)}_σ`, which
is `m_ρ/(d m_σ)` resp. `m_ρ/m_σ` in the paper's normalisation (6.37). -/
theorem eq_6_38 :
    (∀ (n d t : ℕ), 2 * n < d + 2 → (ht : t + 1 ≤ 2 * n) →
      ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), IsPaperBasisPartition G →
      ∀ σ : (partitionBratteli n).Vtx t, 0 < multOf (G.F t (by omega)) σ →
        ∑ ρ : (partitionBratteli n).Vtx (t + 1),
          (if (partitionBratteli n).edge t σ.1 ρ.1 then
            (multOf (G.F (t + 1) ht) ρ : ℝ) / multOf (G.F t (by omega)) σ else 0) = 1) ∧
    (∀ (n d t : ℕ), n < d → (ht : t + 1 ≤ n) →
      ∀ G : ChainGT n (brauerLevel n) d (brauerBratteli n), IsPaperBasisBrauer G →
      ∀ σ : (brauerBratteli n).Vtx t, 0 < multOf (G.F t (by omega)) σ →
        ∑ ρ : (brauerBratteli n).Vtx (t + 1),
          (if (brauerBratteli n).edge t σ.1 ρ.1 then
            (multOf (G.F (t + 1) ht) ρ : ℝ) / multOf (G.F t (by omega)) σ else 0) = 1) ∧
    (∀ (r s d t : ℕ), r ≤ s → r + s < d + 2 → (ht : t + 1 ≤ r + s) →
      ∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)),
        IsWalledOrthoBasis G →
      ∀ σ : (walledBratteli r (r + s)).Vtx t, 0 < multOf (G.F t (by omega)) σ →
        ∑ ρ : (walledBratteli r (r + s)).Vtx (t + 1),
          (if (walledBratteli r (r + s)).edge t σ.1 ρ.1 then
            (multOf (G.F (t + 1) ht) ρ : ℝ) / multOf (G.F t (by omega)) σ else 0) = 1) := by sorry

end FoxmanQFT
