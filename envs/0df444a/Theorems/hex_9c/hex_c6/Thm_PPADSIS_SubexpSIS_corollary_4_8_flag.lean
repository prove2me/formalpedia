-- Prove2me | Theorems.hex_9c.hex_c6.Thm_PPADSIS_SubexpSIS_corollary_4_8_flag
-- name    : PPADSIS.SubexpSIS.corollary_4_8_flag
-- status  : Proved
-- author  : @arka
-- created : 2026-12-01T19:29:30.874718+00:00
-- url     : https://prove2.me/theorems/9cc604fc-8c7b-56ac-b387-1413a519e10b
-- title:
--   Corollary 4.8 — hard EOML from a uuSNARG with leveraged state uniqueness and a tree puzzle hard at difficulty 2^H against non-faulty solvers
-- statement:
--   This is the complexity-leveraging route from a uuSNARG and an average-case tree puzzle to $\mathsf{PPAD}$ hardness (Theorem 4.7 and Corollary 4.8).
--
--   Let $\mathcal U=(H,\mathsf{Setup},\mathsf{Preprocess},\mathsf{Initialize},\mathsf{Update},\mathsf{Verify},\mathsf{Output})$ be a uuSNARG for regular tree circuits (Definition 4.1: admissible height bound, completeness and succinctness), and let $(F,D)$ be a tree puzzle satisfying the syntax length bounds, efficiency and tree structure of Definition 4.3. Put $L:=2^{H(\lambda)}$ and suppose:
--
--   1. **Hardness at difficulty $L$ against non-faulty solvers.** For $x\gets D(L,1^\lambda)$, every polynomial-size adversary $A$ with
--   $$\Pr[A(x)\notin\{\bot,F(L,x)\}]\le\mathrm{negl}(\lambda)$$
--   also satisfies $\Pr[A(x)=F(L,x)]\le\mathrm{negl}(\lambda)$.
--   2. **Leveraged state uniqueness.** For every polynomial size bound $N$ and every constant $c$, $\mathcal U$ has $(s,\mathrm{negl})$-state uniqueness for the size bound $N$, where
--   $$s(\lambda)=(\lambda+2)^c\cdot 2^{H(\lambda)}.$$
--
--   Then there is a hard distribution of End-of-Metered-Line.
--
--   The proof samples the RSVL instance $\mathrm{RSVL}[\mathcal U,F,D]$ of Figure 7, shows it is a hard distribution of RSVL (Theorem 4.7), and applies the reduction from RSVL to EOML (Theorem 3.3). Together with Corollary 6.16 and Lemma 7.8, this gives Corollary 7.9.
--
--   **Formalization Note** An adversary's circuit has a fixed number of output wires, so abstaining is written with a flag bit: the output $\mathtt{false}::w$ is $\bot$, and $\mathtt{true}::y$ is the answer $y$ (a failed run of the circuit counts as no success). Thus condition 1 reads: if $\Pr[A(x)=\mathtt{true}::w$ with $w\neq F(L,x)]\le\mathrm{negl}$, then $\Pr[A(x)=\mathtt{true}::F(L,x)]\le\mathrm{negl}$. (This replaces `corollary_4_8`, which wrote $\bot$ as the empty output; a fixed-output circuit cannot abstain on some inputs only, so that condition was much weaker than the paper's.) Theorem 4.7 assumes $(s+2L\cdot c,\mathrm{negl})$-uniqueness for every polynomial $s$, for the specific size bound $N$ and cost polynomial $c$ of its construction. Here uniqueness against size $(\lambda+2)^c\,2^{H(\lambda)}$ is assumed for every polynomial $N$ and every $c$; this implies the paper's condition, so the statement is (slightly) weaker than Theorem 4.7.
-- source:
--   Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript sha256 17abad73…), §4.3, Theorem 4.7 and Corollary 4.8

import Mathlib
import Definitions.hex_b4.hex_3c.Def_PPADSIS_SubexpSIS_EOML
import Definitions.hex_a3.hex_8f.Def_PPADSIS_SubexpSIS_UUSNARG
import Definitions.hex_b7.hex_41.Def_PPADSIS_SubexpSIS_TreePuzzle

namespace PPADSIS.SubexpSIS
open Polynomial

theorem corollary_4_8_flag (U : UUSNARG) (hU : U.IsUUSNARG) (Z : TreePuzzle)
    (hZ : Z.SyntaxBounds ∧ Z.Efficient ∧ Z.TreeStructured)
    (hHard : ∀ A : Adversary, A.PolySize →
      (∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ lam : ℕ,
        coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => ∃ w, y = true :: w ∧ w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam) →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ lam : ℕ,
        coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => y = true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam)
    (hUniq : ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, Negligible δ ∧
      U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N) :
    ∃ D : CoinAlg unary, IsHardEOML D := by sorry

end PPADSIS.SubexpSIS
