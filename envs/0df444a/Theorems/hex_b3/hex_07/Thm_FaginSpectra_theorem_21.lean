-- Prove2me | Theorems.hex_b3.hex_07.Thm_FaginSpectra_theorem_21
-- name    : FaginSpectra.theorem_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:41.987269+00:00
-- url     : https://prove2.me/theorems/b30709b6-4f29-53ff-9b39-3f9d6051bc95
-- title:
--   Theorem 21 (corrected: Π, Π₁ boundary conventions): UNIV is NP-complete and UNIV₁ is NP₁-complete
-- statement:
--   For every standard pairing $t$: (1) $\mathrm{UNIV}$ is $\mathrm{NP}$-complete; (2) $\mathrm{UNIV}_1$ is $\mathrm{NP}_1$-complete.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - correction: Π: functions computable by a one-tape deterministic Turing machine in polynomial time (l ↦ l^k) → polynomial time l ↦ (l + 2)^k; reason: boundary convention: with l^k the value at the empty word is computed in 0 steps, which forces f(Λ) = Λ; then Σ* (in NP through a machine with q₀ = q_A) has no ∝-reduction to a set of binary numerals or to REAL, and Theorems 21(1) and 36 fail as printed; the bound (l + 1)^k still allows one step at Λ (len f(Λ) ≤ 1), and no one-digit numeral is in UNIV and no word of length ≤ 1 is in REAL, so the bound is (l + 2)^k, which allows any fixed value at Λ; (l + 2)^k ≤ l^{2k} for l ≥ 2, so Π agrees with the printed class on inputs of length ≥ 2 up to the choice of k (DISPROOF.md)
--   - correction: Π₁: computable by a one-tape deterministic Turing machine in exponential time (l ↦ 2^{kl}), with len(f(w)) ≤ c · len(w) for each w in the domain of f → time l ↦ 2^{k(l+1)}, with len(f(w)) ≤ c · (len(w) + 1); reason: boundary convention: the printed length bound forces f(Λ) = Λ, so Σ* ∈ NP₁ has no ∝₁-reduction to a set of binary numerals and Theorem 21(2) and Corollary 23 fail as printed; the printed time 2^{k·0} = 1 step at Λ still forces len f(Λ) ≤ 1, and no one-digit numeral is in UNIV₁, so the time bound is also repaired; for nonempty w both repaired bounds are the printed ones up to doubling c and k (DISPROOF.md)
--   - reading: 'it is clear how to modify our definitions to get the usual notion of a function f computable by a deterministic one-tape Turing machine' (p. 51) → M computes the value v at w within t steps: from w̄ it enters q_A within t steps with tape contents v (through an injective map of output symbols into Γ ∖ {B}) followed only by non-output symbols; reason: the page does not fix the output convention; a machine of Section 3 cannot print blanks, so squares it erases must carry a non-output symbol
--   - reading: Gödel numbers 'essentially letting the Gödel number be the concatenation of the entries of the table of transitions, with the # sign used as a separator … For details, see [13, pp. 102-103]' (p. 65) → one concrete numbering (MachM.godelNum): the naturals q₀, q_A, q_R, B, |K|, K, |Γ|, Γ and the table entries q, a, #options, (p, a', d)… in binary separated by #, read as the positive integer 1 c(x₁) c(x₂)… with c(0)=00, c(1)=01, c(#)=10; machines of M are MachM data (states and symbols naturals, input symbols the tape symbols 0 and 1, one or two ordered options per move, recognizing binary numerals); reason: the page fixes the numbering only up to this description; any numbering of this kind serves the paper's arguments
--   - reading: V(i, s, n): 'If on the kth step in the simulation, there is an option, then take the first (second) option if the kth digit in s is a 0 (1); if s is not of length at least k, then halt and reject' (p. 65) → GuidedAccepts: at most len(s) guided steps; step k takes option 1 or 2 by the kth digit of s when there are two options; reason: the length test is read as applying at every step (the proof of Theorem 21 bounds the simulation time by len(s))
--   - reading: t any standard one-one map from (Z⁺)³ onto Z⁺ with t, t⁻¹ ∈ Π ∩ Π₁ and a, b, c ≤ t(a, b, c) (p. 65) → t : ℕ+ × ℕ+ × ℕ+ → ℕ+ universally quantified under IsStdPairing: bijective, computed on the words a#b#c (binary, over {0,1,#}) by a function in Π and in Π₁, inverted on binary numerals by a function in Π and in Π₁, and bounding each argument; reason: the page does not say how triples are presented to a machine; t is quantified over every such map, as the page's 'any'
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 21, p. 66 (PDF 25)

import Definitions.hex_b4.hex_fc.Def_FaginSpectra_Universal
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 21 (p. 66, PDF 25). For every standard pairing `t`: (1) `UNIV` is `NP`-complete;
(2) `UNIV₁` is `NP₁`-complete. -/
theorem theorem_21 (t : ℕ+ × ℕ+ × ℕ+ → ℕ+) (ht : IsStdPairing t) :
    NPComplete (numLang (UNIV t)) ∧ NP1Complete (numLang (UNIV1 t)) := by sorry

end FaginSpectra
