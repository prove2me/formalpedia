-- Prove2me | Theorems.hex_ae.hex_30.Thm_FaginSpectra_theorem_27
-- name    : FaginSpectra.theorem_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:44.329972+00:00
-- url     : https://prove2.me/theorems/ae30722a-bf5f-5f47-a931-78f72f00552a
-- title:
--   Theorem 27 (corrected: NP with time $(l+1)^k$, Π with time $(l+2)^k$): $\mathrm{NP}=\mathrm P$ iff a $\Pi$ function maps clocked NTMs to equivalent polynomial-time DTMs
-- statement:
--   $\mathrm{NP}=\mathrm P$ iff there are a constant $k$ and a function $f\in\Pi$ such that for each Gödel number $i$ and each positive integer $r$, $T_{f(i,r)}$ is a one-tape deterministic Turing machine which operates in time $l\mapsto l^{kr}$ and recognizes the same set as $T_i^r$; hence, if $T_i$ operates (nondeterministically) in time $l\mapsto l^r$, then $T_{f(i,r)}$ recognizes the same set as $T_i$.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - correction: Π: functions computable by a one-tape deterministic Turing machine in polynomial time (l ↦ l^k) → polynomial time l ↦ (l + 2)^k; reason: boundary convention: with l^k the value at the empty word is computed in 0 steps, which forces f(Λ) = Λ; then Σ* (in NP through a machine with q₀ = q_A) has no ∝-reduction to a set of binary numerals or to REAL, and Theorems 21(1) and 36 fail as printed; the bound (l + 1)^k still allows one step at Λ (len f(Λ) ≤ 1), and no one-digit numeral is in UNIV and no word of length ≤ 1 is in REAL, so the bound is (l + 2)^k, which allows any fixed value at Λ; (l + 2)^k ≤ l^{2k} for l ≥ 2, so Π agrees with the printed class on inputs of length ≥ 2 up to the choice of k (DISPROOF.md)
--   - reading: 'it is clear how to modify our definitions to get the usual notion of a function f computable by a deterministic one-tape Turing machine' (p. 51) → M computes the value v at w within t steps: from w̄ it enters q_A within t steps with tape contents v (through an injective map of output symbols into Γ ∖ {B}) followed only by non-output symbols; reason: the page does not fix the output convention; a machine of Section 3 cannot print blanks, so squares it erases must carry a non-output symbol
--   - reading: Gödel numbers 'essentially letting the Gödel number be the concatenation of the entries of the table of transitions, with the # sign used as a separator … For details, see [13, pp. 102-103]' (p. 65) → one concrete numbering (MachM.godelNum): the naturals q₀, q_A, q_R, B, |K|, K, |Γ|, Γ and the table entries q, a, #options, (p, a', d)… in binary separated by #, read as the positive integer 1 c(x₁) c(x₂)… with c(0)=00, c(1)=01, c(#)=10; machines of M are MachM data (states and symbols naturals, input symbols the tape symbols 0 and 1, one or two ordered options per move, recognizing binary numerals); reason: the page fixes the numbering only up to this description; any numbering of this kind serves the paper's arguments
--   - reading: T_i^r: a two-tape nondeterministic machine simulating T_i on n for at most (len n)^r steps with a clock, rejecting otherwise (p. 68) → the set T_i^r recognizes: clockedSet i r = {n : T_i accepts n within (len n)^r steps}; reason: Theorem 27 uses T_i^r only through 'recognizes the same set as T_i^r'
--   - reading: f ∈ Π applied to (i, r); 'the machine T_{f(i,r)}' → f : {0,1,#}* → {0,1}* in Π on the words i#r (binary), whose value at i#r is the binary representation of a positive integer j, and T_{f(i,r)} is the machine of M with Gödel number j; reason: the page does not say how the pair is presented; this is the presentation used for triples
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 27, p. 69 (PDF 28)

import Definitions.hex_b4.hex_fc.Def_FaginSpectra_Universal
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 27 (p. 69, PDF 28). `NP = P` iff there are
a constant `k` and a function `f ∈ Π` such that for each Gödel number `i` and each positive
integer `r`, `T_{f(i,r)}` is a one-tape deterministic Turing machine which operates in time
`l ↦ l^{kr}` and recognizes the same set as `T_i^r`; hence, if `T_i` operates in time
`l ↦ lʳ`, then `T_{f(i,r)}` recognizes the same set as `T_i`. -/
theorem theorem_27 :
    NPeqP ↔ ∃ (k : ℕ) (f : List Sym3 → List Bool),
      InPiOn (Set.range fun x : ℕ+ × ℕ+ => pairWord x.1 x.2) f ∧
      ∀ i r : ℕ+, (∃ M : MachM, M.IsT i) →
        ∃ (j : ℕ+) (M' : MachM), f (pairWord i r) = binRep j ∧ M'.IsT j ∧
          M'.toNTM.IsDeterministic ∧
          M'.toNTM.OperatesInTime (fun l => l ^ (k * (r : ℕ))) ∧
          M'.toNTM.lang = numLang (clockedSet i r) ∧
          ∀ M : MachM, M.IsT i → M.toNTM.OperatesInTime (fun l => l ^ (r : ℕ)) →
            M'.toNTM.lang = M.toNTM.lang := by sorry

end FaginSpectra
