-- Prove2me | Theorems.hex_a1.hex_8c.Thm_FoxmanQFT_lemma_E_6
-- name    : FoxmanQFT.lemma_E_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:09.009705+00:00
-- url     : https://prove2.me/theorems/a18cb42c-7326-5342-a19d-f70d54a24177
-- title:
--   Lemma E.6 — norm ratios approximate multiplicity ratios
-- statement:
--   There is an absolute constant $C$ such that for $A\in\{P_n(d),P_{n-1/2}(d),B_n(d),B_{r,s}(d)\}$ (paper's basis) with next smaller member $C$ of its chain, $\delta:=d^{-1/2}|A|\le1/2$, $\sigma\in\mathrm{Res}(\rho)$ and paths $P,Q$ to $\sigma$:
--   $$\left|\frac{\|E^\rho_{P\circ\rho,Q\circ\rho}\|_2^2}{\|E^\sigma_{PQ}\|_2^2}-r_{\rho,\sigma}\right|\le C\delta\quad\text{(E.11)},\qquad\left|\frac{\|E^\rho_{P\circ\rho,Q\circ\rho}\|_2}{\|E^\sigma_{PQ}\|_2}-\sqrt{r_{\rho,\sigma}}\right|\le C\delta\quad\text{(E.12)}.$$
--   The norm of $E^\sigma_{PQ}$ is taken in the scaled basis of $C$.
--
--   Differences from the source:
--   - reading: O(δ) → C δ with an absolute C; reason: explicit absolute constant in place of the O-notation
--   - reading: δ = d^{−1/2}|A| with d ≫ poly(|A|) (pp. 29, 68) → hypothesis d^{−1/2}|A| ≤ 1/2; reason: the regime the proofs need (Lemma A.4 needs ε < 1); the paper's O-bounds are asymptotic in it
--   - encoding: r_{ρ,σ} of (6.37) → m^{(n)}_ρ/m^{(n)}_σ in the common Schur representation; reason: equal to (6.37), see Eq. (6.38)
--   - reading: ‖E^σ_PQ‖₂ → norm in C's own scaled basis; reason: the proof's scaling factors d^n, d^{n−1}
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
--   - encoding: P_{n−1/2}(d) with the propagating number omitting the block of n, n′ (p. 23) → level 2n − 1 of the chain (5.23) inside n columns (= halfSet n) and pnHalf D = pn D − 1; reason: the block of n, n′ is always propagating
--   - encoding: B_{r,s}(d), n = r + s → r ≤ s; reason: the paper's own WLOG for the chain (5.24), p. 35
--   - generalization: B_{r,s}(d) in the paper's orthogonal form along (5.24), with the matrix entries (D.12)–(D.15) → every orthogonal-form adapted basis along (5.24) with the labels of Thm 4.15 (`IsWalledOrthoBasis`), no sign condition; reason: the statement does not depend on the phase of a path vector, and the paper's walled basis, whatever its phases, is one such basis (Appendix D.2, p. 60, does not fix the phases along (5.24))
--   - encoding: δ = d^{−1/2}|A| for B_{r,s}(d) → the walled clause assumes d ≥ 1; reason: δ is undefined at d = 0 (possible only for B_{0,1}); in Lean 1/√0 = 0 would make the regime hypothesis hold vacuously there
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma E.6, p. 68

import Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis

namespace FoxmanQFT

open SemisimpleQFT

/-- Lemma E.6 (arXiv:2605.05337v2, p. 68). There is an absolute constant `C` such that for
`A ∈ {P_n(d), P_{n-1/2}(d), B_n(d), B_{r,s}(d)}` (paper's basis, `d` in the semisimple range) with
the next smaller member `C` of its chain (Section 5.3), `δ := d^{-1/2} |A| ≤ 1/2`, an irrep `ρ` of
`A`, an irrep `σ ∈ Res(ρ)` of `C` and paths `P, Q` to `σ`:
`|‖E^ρ_{P∘ρ,Q∘ρ}‖₂² / ‖E^σ_{PQ}‖₂² - r_{ρ,σ}| ≤ C δ` (E.11) and
`|‖E^ρ_{P∘ρ,Q∘ρ}‖₂ / ‖E^σ_{PQ}‖₂ - √r_{ρ,σ}| ≤ C δ` (E.12), with `r_{ρ,σ}` as in (6.37) (here the
ratio of the multiplicities in the common Schur representation, see `eq_6_38`). The norm of
`E^σ_{PQ}` is taken in the scaled diagram basis of `C`. -/
theorem lemma_E_6 :
    ∃ C : ℝ,
      (∀ (n d : ℕ), 1 ≤ n → 2 * n < d + 2 →
        (Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), IsPaperBasisPartition G →
        ∀ (p : (G.F (2 * n) le_rfl).Idx) (q : (G.F (2 * n - 1) (by omega)).Idx),
          restrict p.row (2 * n - 1) (by omega) = q.row →
          restrict p.col (2 * n - 1) (by omega) = q.col →
          let a := (diagBasis (partitionLevel n (2 * n)) d).norm ((G.F (2 * n) le_rfl).EI p)
          let b := (diagBasis (partitionLevel n (2 * n - 1)) d).norm
            ((G.F (2 * n - 1) (by omega)).EI q)
          let rr := (schurMult (G.F (2 * n) le_rfl) p.row : ℝ) /
            schurMult (G.F (2 * n - 1) (by omega)) q.row
          let δ := (Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d
          |a ^ 2 / b ^ 2 - rr| ≤ C * δ ∧ |a / b - Real.sqrt rr| ≤ C * δ) ∧
      (∀ (n d : ℕ), 1 ≤ n → 2 * n < d + 2 →
        (Nat.card (partitionLevel n (2 * n - 1)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (2 * n - 1) (partitionLevel n) d (partitionBratteli n),
          IsPaperBasisPartition G →
        ∀ (p : (G.F (2 * n - 1) le_rfl).Idx) (q : (G.F (2 * n - 2) (by omega)).Idx),
          restrict p.row (2 * n - 2) (by omega) = q.row →
          restrict p.col (2 * n - 2) (by omega) = q.col →
          let a := (diagBasis (partitionLevel n (2 * n - 1)) d).norm
            ((G.F (2 * n - 1) le_rfl).EI p)
          let b := (diagBasis (partitionLevel n (2 * n - 2)) d).norm
            ((G.F (2 * n - 2) (by omega)).EI q)
          let rr := (schurMult (G.F (2 * n - 1) le_rfl) p.row : ℝ) /
            schurMult (G.F (2 * n - 2) (by omega)) q.row
          let δ := (Nat.card (partitionLevel n (2 * n - 1)) : ℝ) / Real.sqrt d
          |a ^ 2 / b ^ 2 - rr| ≤ C * δ ∧ |a / b - Real.sqrt rr| ≤ C * δ) ∧
      (∀ (n d : ℕ), 1 ≤ n → n < d → (Nat.card (brauerLevel n n) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT n (brauerLevel n) d (brauerBratteli n), IsPaperBasisBrauer G →
        ∀ (p : (G.F n le_rfl).Idx) (q : (G.F (n - 1) (by omega)).Idx),
          restrict p.row (n - 1) (by omega) = q.row → restrict p.col (n - 1) (by omega) = q.col →
          let a := (diagBasis (brauerLevel n n) d).norm ((G.F n le_rfl).EI p)
          let b := (diagBasis (brauerLevel n (n - 1)) d).norm ((G.F (n - 1) (by omega)).EI q)
          let rr := (schurMult (G.F n le_rfl) p.row : ℝ) / schurMult (G.F (n - 1) (by omega)) q.row
          let δ := (Nat.card (brauerLevel n n) : ℝ) / Real.sqrt d
          |a ^ 2 / b ^ 2 - rr| ≤ C * δ ∧ |a / b - Real.sqrt rr| ≤ C * δ) ∧
      (∀ (r s d : ℕ), r ≤ s → 1 ≤ r + s → r + s < d + 2 → 0 < d →
        (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)),
          IsWalledOrthoBasis G →
        ∀ (p : (G.F (r + s) le_rfl).Idx) (q : (G.F (r + s - 1) (by omega)).Idx),
          restrict p.row (r + s - 1) (by omega) = q.row →
          restrict p.col (r + s - 1) (by omega) = q.col →
          let a := (diagBasis (walledLevel r (r + s) (r + s)) d).norm ((G.F (r + s) le_rfl).EI p)
          let b := (diagBasis (walledLevel r (r + s) (r + s - 1)) d).norm
            ((G.F (r + s - 1) (by omega)).EI q)
          let rr := (schurMult (G.F (r + s) le_rfl) p.row : ℝ) /
            schurMult (G.F (r + s - 1) (by omega)) q.row
          let δ := (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d
          |a ^ 2 / b ^ 2 - rr| ≤ C * δ ∧ |a / b - Real.sqrt rr| ≤ C * δ) := by sorry

end FoxmanQFT
