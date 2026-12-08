-- Prove2me | Theorems.hex_73.hex_ce.Thm_FaginSpectra_theorem_36
-- name    : FaginSpectra.theorem_36
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:20.931989+00:00
-- url     : https://prove2.me/theorems/73ced6b2-171c-5be0-8a04-645f8ec3e10c
-- title:
--   Theorem 36 (corrected: NP with time $(l+1)^k$, Π with time $(l+2)^k$): REAL is NP-complete and recognized by a two-tape NTM in real time
-- statement:
--   REAL is an $\mathrm{NP}$-complete set, and REAL is recognized by a two-tape nondeterministic Turing machine in real time (time $l\mapsto l+1$).
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - correction: Π: functions computable by a one-tape deterministic Turing machine in polynomial time (l ↦ l^k) → polynomial time l ↦ (l + 2)^k; reason: boundary convention: with l^k the value at the empty word is computed in 0 steps, which forces f(Λ) = Λ; then Σ* (in NP through a machine with q₀ = q_A) has no ∝-reduction to a set of binary numerals or to REAL, and Theorems 21(1) and 36 fail as printed; the bound (l + 1)^k still allows one step at Λ (len f(Λ) ≤ 1), and no one-digit numeral is in UNIV and no word of length ≤ 1 is in REAL, so the bound is (l + 2)^k, which allows any fixed value at Λ; (l + 2)^k ≤ l^{2k} for l ≥ 2, so Π agrees with the printed class on inputs of length ≥ 2 up to the choice of k (DISPROOF.md)
--   - reading: 'it is clear how to modify our definitions to get the usual notion of a function f computable by a deterministic one-tape Turing machine' (p. 51) → M computes the value v at w within t steps: from w̄ it enters q_A within t steps with tape contents v (through an injective map of output symbols into Γ ∖ {B}) followed only by non-output symbols; reason: the page does not fix the output convention; a machine of Section 3 cannot print blanks, so squares it erases must carry a non-output symbol
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 36, p. 71 (PDF 30)

import Definitions.hex_29.hex_9d.Def_FaginSpectra_REAL
import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 36 (p. 71, PDF 30). `REAL` is `NP`-complete, and `REAL` is recognized by a two-tape
nondeterministic Turing machine in real time (time `l ↦ l + 1`). -/
theorem theorem_36 :
    NPComplete REAL ∧
    ∃ M : NTM Sym4, M.m = 2 ∧ M.OperatesInTime (fun l => l + 1) ∧ M.lang = REAL := by sorry

end FaginSpectra
