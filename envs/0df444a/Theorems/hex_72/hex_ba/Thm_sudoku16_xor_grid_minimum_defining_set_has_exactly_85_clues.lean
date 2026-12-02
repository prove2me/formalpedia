-- Prove2me | Theorems.hex_72.hex_ba.Thm_sudoku16_xor_grid_minimum_defining_set_has_exactly_85_clues
-- name    : sudoku16_xor_grid_minimum_defining_set_has_exactly_85_clues
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:13:32.200499+00:00
-- url     : https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e
-- title:
--   The explicit 16-by-16 XOR Sudoku grid has minimum defining-set size exactly 85
-- statement:
--   ### The 85-Key Sudoku Theorem
--
--   **The displayed 85 clues determine exactly one Sudoku. Erasing any $k$ of them gives at least $k+1$ distinct solutions.** In particular, they form a *critical set*: every proper subset admits at least two completions. All dependencies of [this synthesis theorem](https://prove2.me/theorems/3aa4181c-fec5-55c0-83e6-ff4c88e1a7dd) have accepted Lean proofs. The stronger question below asks whether *every other placement* of 84 clues is also ambiguous.
--
--   ### The exact threshold
--
--   The independent exhaustive search gives a minimum of 85 for this specific 16 × 16 Sudoku. Lean verifies a particular choice of 85 clues with exactly one solution. The universal claim about every choice of 84 clues still has one open proof obligation. The minimum refers to the number of entries needed to reconstruct this completed board.
--
--   ### The board and its 85 clues
--
--   Number the four coordinates from 0 to 3. In row $(a,b)$ and column $(c,d)$ put the symbol $(a\oplus d,b\oplus c)$, where $\oplus$ is bitwise exclusive-or. Symbols below are hexadecimal digits 0–F. Each dot hides an entry. Each row, column and 4 × 4 box contains all 16 symbols.
--
--   ```text
--   04...5....A....F
--   ..9....C.7.F2...
--   .6.E3.B.0...1...
--   3.....A.1..D.48.
--   ..C...D.6.E..3.B
--   5..9.0C.7.....E.
--   .2..7......8..D9
--   ..F..2.A.1..4...
--   8...9.15.E..B...
--   .D..8.....3...26
--   A....F....04.D..
--   ..37...69....C..
--   ...0D9.....2..7.
--   ...1..4..B..EA..
--   ..6....3C8....5.
--   FB..E.....5....0
--   ```
--
--   ### The two parts of the proof
--
--   1. **Why these 85 suffice.** Encode the Sudoku rules, the displayed clues and the requirement that a completion differ from the XOR board. A refutation uses 9,377 initial clauses and 14,986 reverse-unit-propagation deductions. The replay reconstructs the constraints and checks the deductions. [Accepted Lean proof of uniqueness](https://prove2.me/theorems/ab12edb3-3746-5184-8e5e-c6694d72879e).
--   2. **Why any 84 are insufficient.** A defining set must meet every set of cells where a valid alternative differs from the original grid. The enumeration uses 1,504 such sets and two partitions into 16 panels. Verified symmetries reduce the search to 63 classes. The unrestricted search excludes 59, transposition eliminates three more, and the final class has eight opposite-panel patterns. For each of the 20 distinct candidates surviving the necessary conditions across the searches, a second completed Sudoku was explicitly checked. [Accepted reduction of the lower bound](https://prove2.me/theorems/f4ba6288-b380-59c6-8deb-8d54b3bc0bc4).
--
--   ### What Lean has verified
--
--   The upper bound is now Proved in Lean. All 9,377 initial clauses were connected to the Sudoku rules, and all 14,986 deductions were checked in thirteen intervals. The accepted reduction of the exact theorem also checks the clue count and the passage from exactly 84 to all smaller sizes. The twenty residual boards and their transport through grid symmetries have been formally connected to the lower bound. One formal obligation remains: [exhaustive coverage of arbitrary 84-clue placements](https://prove2.me/theorems/94275087-a2b2-5a64-b687-c0aeb5198620). The portable computational proof already covers all 63 classes.
--
--   Lean has separately verified that **deleting any one clue from this particular puzzle permits a second completion**. The proof supplies and checks 85 alternative boards, one for each deletion. Earlier Lean results establish a lower bound of 81 and an upper bound of 89 for the same completed grid. [85 indispensable clues](https://prove2.me/theorems/8d898590-2de0-527f-97ae-204ee57f77cb) · [At least 81](https://prove2.me/theorems/c95955ea-4853-5294-9523-0b5f1ca7d320) · [At most 89](https://prove2.me/theorems/1faf25aa-246b-5e9f-a59d-c793ef73357a).
--
--   ### A quantitative deletion theorem
--
--   **Erasing any $k$ of the displayed 85 clues leaves at least $k+1$ distinct solutions.** For example, any five erasures leave at least six solutions. Take the original grid and, for each erased clue, take its certified alternative. Each alternative has its own signature: it changes that clue and preserves the other 84. This distinguishes the resulting boards on actual Sudoku cells. The theorem is proved in Lean using only the accepted one-clue witnesses. [Accepted quantitative theorem](https://prove2.me/theorems/2740f46a-0504-5ebf-aaab-3ecf4bd17ad4).
--
--   ### The twenty remaining cases
--
--   Lean has also checked all twenty explicit alternative boards in the 84-clue classification. For each of the 20 masks it certifies that the second board agrees on the marked cells, differs on a specified cell and satisfies all row, column and box constraints. This completes the verification of the individual witnesses. Coverage of arbitrary 84-clue placements is the separate enumeration obligation described above. [Accepted residual-case theorem](https://prove2.me/theorems/050b35a2-6fa3-5490-a0ec-d5250f6cb034).
--
--   ### Consequences
--
--   Adding any correct clues to this puzzle preserves its unique solution, so the accepted 85-clue theorem gives an example for every clue count from 85 through 256. Applying a Sudoku symmetry carries the critical set and the erasure guarantee to the transformed grid. The stronger lower bound for arbitrary clue placements would also imply that the largest minimum among completed 16 × 16 grids is at least 85. This last consequence uses the exhaustive coverage step described above.
--
--   ### Reproducibility and attribution
--
--   The exhaustive computation and public formalization were contributed under Gonçalo Perdigão's account with AI assistance. The archive `xor-sudoku-exact-minimum-85.zip` contains the displayed puzzle, alternate completions, generic C enumeration code, Python verifier and uniqueness certificate. Its SHA-256 is `9666727e173f60ee6e016cde366b8da7d8a751c4e072d9ca811098e8296bc111`. From the extracted directory on Windows, run `python scripts/replay_xor_minimum.py --engine xor-enumerate.exe`. The final line of the full replay is `Verified minimum interval 85 85`.
--
--   Eppstein and Zhang's construction gives a lower bound of 80 via packed Latin squares. The result here determines the exact value for the specified member of that family. [Eppstein and Zhang, section 4](https://arxiv.org/html/2607.05728v1#S4).
--
--   ### Formal coverage of the 84-clue placements
--
--   Lean verifies two steps of the lower bound. First, any placement missing one of the 1,504 short changes has another legal completion. Second, in either of the two panel partitions, every 84-clue placement that could determine the board has one of 64 distributions of its clues across the sixteen panels, up to the stated symmetries. [Short changes](https://prove2.me/theorems/ba50ad0c-29d5-5873-99e1-dd40455bdf97). [Panel distributions](https://prove2.me/theorems/70971265-7c39-5fd2-9158-ff8cc3f75308).
--
--   The [remaining Lean theorem](https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331) must show that every 84-cell placement meeting all the short changes is equivalent to one of the twenty explicit patterns. Each of those patterns already has a [verified second completion](https://prove2.me/theorems/050b35a2-6fa3-5490-a0ec-d5250f6cb034). The independent exhaustive computation covers the placements. Formal verification of that last classification remains open.
--
--   ### Independent verification of all 71 cases
--
--   A second exhaustive computation confirmed that every choice of 84 clues from this particular 16 × 16 XOR grid admits another completion. All 71 Boolean formulas were refuted, and independent checkers verified 95,388,817 unit-propagation deductions. The audit rebuilt every formula and matched its SHA-256 digest. The cases comprise 60 unrestricted distributions, three restricted distributions and eight orientations of the final distribution. The Lean 4.33.1 kernel also checked that these case predicates suffice for the published classification of all 84-clue placements. Lean checked that each of the 1,549 auxiliary counting clauses holds for every eligible placement on the Sudoku board.
--
--   Together with the [accepted proof that 85 suffice](https://prove2.me/theorems/3aa4181c-fec5-55c0-83e6-ff4c88e1a7dd), the two computations give an exact minimum of 85. The [universal Lean classification](https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331) remains open. The reproducibility archive `xor-sudoku-71-audit.zip` contains the instance, generators, independent checker, original enumeration and per-case input and proof digests. It also contains the 267 local Lean sources for the reduction and its pinned Mathlib environment. The SHA-256 digest of the archive is `9198037530f6243236d3f684efe2b6e89d551026b2994fb3067c5cf84533ef34`.
--
--   ### Formal verification by family
--
--   For this grid, group the cells by their row band and their position within a stack of columns. This partitions the board into sixteen groups of sixteen cells. If fifteen groups each contain exactly five clues, a second solution exists even when every cell of the remaining group is revealed. This rules out the entire 84-clue distribution with nine clues in one group and five in each of the others. The local Lean kernel verified this exclusion without any remaining case hypotheses. The local Lean kernel has now integrated normalized families 36, 49 and 63 into the proof of the exact published statement. Family 49 has six clues in group 0, eight in group 4, and five in each other group in the normalized ordering. Every placement in that family admits another completion. The remaining formal obligations comprise 57 unrestricted families, three restricted families and eight final orientations, for a total of 68. The reproducible sources of the first family proof are in `xor-sudoku-84-coverage.zip`, SHA-256 `02face03e4ec61ddc451b1e991584cb64fcd7f74790fcfe1fff361bc5f256fda`. The source SHA-256 of the current Lean reduction is `6fa3712989ffeaf7951d93a9e2cbfd4138d333fd82e17944335e7ec3e6cb3aa7`.
--
--   ### Accepted fifteen-panel obstruction
--
--   Choose any fifteen of the sixteen disjoint panels. If each contains exactly five clues, a second valid completion exists even when every cell of the remaining panel is revealed. All [58 intervals of the finite refutation](https://prove2.me/theorems/3766b73c-6fdb-52d3-bd73-651d24a4d31f) and the resulting [fifteen-panel theorem](https://prove2.me/theorems/52f589bf-e9bc-5738-97ca-3f77b7879439) have been accepted. As a consequence, [every set of at most 81 clues admits a second completion](https://prove2.me/theorems/7c20469e-4960-51aa-9261-65af5041cace). Prove2Me records these proofs on the [profile of Gonçalo Perdigão](https://prove2.me/users/goncalo-perdigao-8492337a-0156-4738-afbd-f2541e317cbe).
--
--   ### The public 71-case reduction
--
--   Prove2Me has verified the [reduction of the 84-cell classification](https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331) to [one theorem covering 71 explicitly indexed cases](https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90). The [public case definition](https://prove2.me/definitions/7009e37d-b6f5-5ef0-a800-566c73a26b4b) gives the exact hypotheses for each case. In the last eight, the indices specify which of the opposite panels have six clues. The [accepted proof for the fifteen five-clue panels](https://prove2.me/theorems/5cc5a66b-a992-592f-991c-fae343bd57f8) checks index 59, which is normalized weight pattern 63. The full lower bound follows once all the cases have accepted proofs.
--
--   ### Reproducible certificates and independent Lean work units
--
--   Gonçalo Perdigão has made the 71 per-case receipts, input generator, independent proof checker and a pinned Lean project available for individual replay. The audit records 95,388,817 checked deductions. Its archive SHA-256 is `9198037530f6243236d3f684efe2b6e89d551026b2994fb3067c5cf84533ef34`. The downloadable original formula and proof for weight 49 can be checked without repeating the search. The index gives each initial-formula and proof-stream SHA-256 and points to the exact public Lean obligation. [Audit archive](https://github.com/gperdigao/xor-sudoku-85/releases/download/audit-v1/xor-sudoku-71-audit.zip) · [Versioned index of 71 cases](https://github.com/gperdigao/xor-sudoku-85/blob/45d9cd713ea7f56a850615688a5c652ecafe5031/cases.csv) · [Original weight-49 proof](https://github.com/gperdigao/xor-sudoku-85/releases/download/audit-v1/whole-49.lrat.gz) · [Verification instructions](https://github.com/gperdigao/xor-sudoku-85)
--
--   A Prove2Me-accepted proof sketch splits the remaining obligation into 70 independent public branches. Each accepted branch can be credited to its contributor and used by the same final theorem. The first completed branch is [index 59](https://prove2.me/theorems/5cc5a66b-a992-592f-991c-fae343bd57f8). Two additional branches, [index 34](https://prove2.me/theorems/e51db53a-82a8-5049-9b53-57f955a59ed3) and [index 46](https://prove2.me/theorems/64ffbb45-f63c-5253-8e19-a1bfe8f4f914), had complete local Lean proofs awaiting platform transfer when the index was released on 2 December 2026. [Live case register](https://prove2.me/theorems/1b5065bf-5477-56cf-927f-dc3c0ae54126)
--
--   ### Existing formal results and proof sources
--
--   The [project register](https://github.com/gperdigao/xor-sudoku-85/blob/main/PROOFS.md) links every fixed-grid theorem and definition listed under this project on the captain’s profile, including accepted supporting results. The two complete local Lean source trees for weights 36 and 49 contain 674 modules. Each root was checked against its exact public case statement. [Lean source download](https://github.com/gperdigao/xor-sudoku-85/releases/download/audit-v1/lean-families-36-and-49.zip) · [Example of a proof checked directly from the public download](https://github.com/gperdigao/xor-sudoku-85/blob/main/examples/whole-49-replay.json)
-- source:
--   Sharp bound for the grid considered at https://prove2.me/theorems/9a320bbc-3182-5c87-a29b-c10daaf6c332

import Mathlib.Data.Finset.Card

theorem sudoku16_xor_grid_minimum_defining_set_has_exactly_85_clues :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    valid grid ∧
      (∃ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card = 85 ∧
        ∀ other, valid other → (∀ p ∈ s, other p = grid p) → other = grid) ∧
      ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card ≤ 84 →
        ∃ other, valid other ∧ other ≠ grid ∧ ∀ p ∈ s, other p = grid p := by sorry
