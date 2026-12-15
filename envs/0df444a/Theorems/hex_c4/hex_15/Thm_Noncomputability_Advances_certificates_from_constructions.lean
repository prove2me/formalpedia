-- Prove2me | Theorems.hex_c4.hex_15.Thm_Noncomputability_Advances_certificates_from_constructions
-- name    : Noncomputability.Advances.certificates_from_constructions
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:15:17.357683+00:00
-- url     : https://prove2.me/theorems/c415147d-6d0c-502a-a0c9-89e6c4cd0815
-- title:
--   Decay certificates and the sharp estimation threshold from two constructions
-- statement:
--   Assume two uniform constructions. First, a program is mapped computably to a finite permutation test whose value is one exactly when the program halts on zero. Second, a computably described family of such tests has a computable real rational channel simulation. Its minimum output entropy per use tracks the rejection probability times a growing scale, up to a baseline approximable within one bit and bounded errors uniform in the blocklength. The upper estimate is available at every stage and the converse for every sufficiently large stage of each test.
--
--   **Conclusion**
--
--   The input consists of a nonzero real rational orthogonal projection $\Pi$ with both bipartite dimensions and a nonnegative rational rate $R$. For $n\ge1$ let $\omega_n(R)$ be the largest squared projection norm onto the range of $\Pi^{\otimes n}$ among unit vectors of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across the two groups of registers. Write $\Lambda(R)$ for the least nonnegative base with $\omega_n(R)\le\Lambda(R)^n$ for every $n\ge1$.
--
--   1. No computably enumerable predicate recognizes $\Lambda(R)<1$ on valid inputs.
--   2. For any fixed rational $0<b<1$, no such predicate recognizes $\Lambda(R)\le b$.
--   3. For a fixed real $\varepsilon$, a uniform algorithm returning rational estimates on all valid inputs exists exactly in the range
--
--   $$
--   \text{additive error at most }\varepsilon\quad\Longleftrightarrow\quad\varepsilon\ge\tfrac12.
--   $$
--
--   These conclusions follow from the entropy simulation alone once the hard tests are supplied. No transfer to communication capacities is required.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Corollary 7, lines 2092–2141. This is the reduction with the construction hypotheses explicit.

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.certificates_from_constructions (tests : HardTests) (entropy : EntropyConstruction) :
    (¬ RecognizesBase (fun b => b < 1)) ∧
    (∀ b : ℚ, 0 < b → b < 1 → ¬ RecognizesBase (fun x => x ≤ (b : ℝ))) ∧
    (∀ ε : ℝ, EstimatesBase ε ↔ 1 / 2 ≤ ε) := by sorry
