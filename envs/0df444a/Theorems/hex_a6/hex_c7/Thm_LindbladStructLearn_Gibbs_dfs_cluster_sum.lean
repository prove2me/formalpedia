-- Prove2me | Theorems.hex_a6.hex_c7.Thm_LindbladStructLearn_Gibbs_dfs_cluster_sum
-- name    : LindbladStructLearn.Gibbs.dfs_cluster_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:42:54.099914+00:00
-- url     : https://prove2.me/theorems/a6c7ecf4-b736-4b82-bcca-a6fac5fc3118
-- title:
--   Cluster sum over the depth-first enumeration
-- statement:
--   Let $S$ be a list of records containing no $0$, with valid sites and letters. Summing the Möbius weights $\mathrm{Wt}(D\setminus\{0\})$ over all clusters $D$ produced by the include/exclude enumeration from the root, restricted to size $<m$, gives the truncated expansion:
--   $$\sum_{D\in\mathrm{Ext}}\mathrm{Wt}\big(T_m\big)(D\setminus\{0\})=T_m\big(P;\{Q_q\}_{q\in S},z\big).$$
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem dfs_cluster_sum {n : ℕ} (im : ℤ → ℤ) (k m : ℕ) (hm : 1 ≤ m) (rA : ℤ) (S : List ℤ)
    (hS0 : ∀ q ∈ S, 0 < q)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ Mach.B.sitesL im q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: S, ∀ r : ℤ, 0 ≤ r → r < im q → 1 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3)
    (z : ℤ → ℂ) (L0 : List ℤ) :
    ∑ D ∈ Ext (adjZ im rA) (insert 0 S.toFinset) 0 m (st0 0 L0),
        Wt (Tm (recP (n := n) im k rA) (recP im k) z m) (D.erase 0) =
      Tm (recP (n := n) im k rA) (recP im k) z m S.toFinset := by sorry
end LindbladStructLearn.Gibbs
