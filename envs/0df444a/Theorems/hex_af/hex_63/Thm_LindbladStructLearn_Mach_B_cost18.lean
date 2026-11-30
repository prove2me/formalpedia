-- Prove2me | Theorems.hex_af.hex_63.Thm_LindbladStructLearn_Mach_B_cost18
-- name    : LindbladStructLearn.Mach.B.cost18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:27:30.306604+00:00
-- url     : https://prove2.me/theorems/af63cfad-335b-5622-8e79-1ced3f88e579
-- title:
--   Runtime bound of the 5.18 learner
-- statement:
--   For every $k\ge1$ there are $C\ge1$ and $a\in\mathbb N$ such that for all $n\ge1$, $d$, $0<\beta\le 1/(1000e^6(2kd+1)^8)$, $0<\varepsilon<1$ and $0<\delta<1$, the step budget of the main branch satisfies
--   $$N_{\mathrm{tot}}(k,n,d,\beta,\varepsilon,\delta)\le C\Big(1+\frac{n^k(1+d)^a\log(2n/\delta)}{(\beta\varepsilon)^2}\Big).$$
--   This is the classical runtime bound $O(n^k\mathrm{poly}(d)\log(n/\delta)/(\beta\varepsilon)^2)$ of Theorem 5.18.
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
open C18cost
theorem cost18 (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, ∀ β ε δ : ℝ, 0 < β →
    β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8) → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    (Ntot18 k n d β ε δ : ℝ) ≤ C * (1 + (n : ℝ) ^ k * (1 + d : ℝ) ^ a * Real.log (2 * n / δ) / (β * ε) ^ 2) := by sorry
end LindbladStructLearn.Mach.B
