-- Prove2me | Theorems.hex_92.hex_b3.Thm_NLTMGauged_lemma_6
-- name    : NLTMGauged.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:17.416765+00:00
-- url     : https://prove2.me/theorems/92b33d4e-9cf7-5e89-b757-b6fd15f46dcc
-- title:
--   Lemma 6 — stabilizer completion: a nonzero local stabilizer projector P with PH′P = E*P, E* ≤ ⟨S₀|H′|S₀⟩, rank P | Π d_v, s ≤ Σ log d_v
-- statement:
--   Let $H'=\sum_iO_i$ act on a finite qudit system with local dimensions $d_v\ge2$ (unequal or composite allowed), where each $O_i$ is Hermitian and supported within $A_i$. For every qudit stabilizer state $|S_0\rangle$ there is a nonzero qudit stabilizer projector $P$, defined by $s$ commuting generalized Pauli constraints $g_1,\dots,g_s$ each supported within some $A_i$ ($P$ is the projector onto their common $+1$ eigenspace), such that $PH'P=E_*P$ with $E_*\le\langle S_0|H'|S_0\rangle$. The rank of $P$ divides $\prod_vd_v$, and $s\le\sum_{v\in\bigcup_iA_i}\log_2d_v$. Moreover, every operator supported within some $A_i$ compresses to a scalar on $\operatorname{Im}P$.
--
--   Differences from the source:
--   - encoding: nonzero qudit stabilizer projector defined by s commuting Pauli constraints → the orthogonal projector onto the common +1 eigenspace of s pairwise commuting generalized Paulis, required to be nonzero; reason: a nonzero common +1 eigenspace already excludes a nonidentity scalar in the generated group
--   - reading: log (base not printed) → Real.logb 2 (log₂); reason: the thresholds are derived from 2^{5D/2} and 2^D ≤ c n^{1/5} (Eqs. (21)-(22), (188)-(189)), so log is log₂
--   - encoding: rank P → dimension of the common +1 eigenspace; reason: rank of an orthogonal projector
--   - generalization: the lemma's displayed conclusion PH′P = E*P → also every operator X supported within some A_i satisfies PXP = cP; reason: the paper states this right after the lemma ('Maximality implies PO_iP = c_iP', p. 6) and proves it for every A_i-local operator in Appendix A.1 (pp. 13-14); Corollary 21 states it for qubits; the printed conclusion is kept in full
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Lemma 6, p. 6

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

open Matrix

namespace NLTMGauged

/-- **Lemma 6** (stabilizer completion, arXiv:2609.40220v1, p. 6). Let `H' = Σ_i O_i` act on a
finite qudit system with local dimensions `d_v ≥ 2` (unequal or composite allowed), each `O_i`
Hermitian and supported within `A_i`. For every qudit stabilizer state `|S_0⟩` there is a nonzero
qudit stabilizer projector `P`, defined by `s` commuting generalized Pauli constraints
`g_1, …, g_s` each supported within some `A_i` (`P` the projector onto their common `+1`
eigenspace), with `P H' P = E_* P` and `E_* ≤ ⟨S_0|H'|S_0⟩`; `rank P` divides `Π_v d_v`, and
`s ≤ Σ_{v ∈ ∪_i A_i} log₂ d_v`. Moreover every operator supported within some `A_i` compresses
to a scalar on `Im P` (the remark after the lemma, p. 6, proved on pp. 13-14). -/
theorem lemma_6 {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) (hd : ∀ v, 2 ≤ d v)
    {ι : Type} [Fintype ι] (O : ι → Op d) (hO : ∀ i, (O i).IsHermitian) (A : ι → Finset V)
    (hA : ∀ i, SupportedOn (O i) (A i)) (ψ₀ : Config d → ℂ) (hψ : IsStabilizerState ψ₀) :
    ∃ (s : ℕ) (g : Fin s → Op d),
      (∀ j, IsGenPauli (g j)) ∧ (∀ j j', g j * g j' = g j' * g j) ∧
      (∀ j, ∃ i, SupportedOn (g j) (A i)) ∧
      projOnto (commonFix (Set.range g)) ≠ 0 ∧
      (∀ i, ∀ X : Op d, SupportedOn X (A i) → ∃ c : ℂ,
        projOnto (commonFix (Set.range g)) * X * projOnto (commonFix (Set.range g)) =
          c • projOnto (commonFix (Set.range g))) ∧
      (∃ E : ℝ, projOnto (commonFix (Set.range g)) * (∑ i, O i) * projOnto (commonFix (Set.range g)) =
          (E : ℂ) • projOnto (commonFix (Set.range g)) ∧ E ≤ expect (∑ i, O i) ψ₀) ∧
      Module.finrank ℂ (commonFix (Set.range g)) ∣ ∏ v, d v ∧
      (s : ℝ) ≤ ∑ v ∈ Finset.univ.biUnion A, Real.logb 2 (d v) := by sorry

end NLTMGauged
