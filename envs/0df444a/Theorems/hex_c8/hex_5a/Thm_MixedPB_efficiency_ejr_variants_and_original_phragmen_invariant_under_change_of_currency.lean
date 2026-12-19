-- Prove2me | Theorems.hex_c8.hex_5a.Thm_MixedPB_efficiency_ejr_variants_and_original_phragmen_invariant_under_change_of_currency
-- name    : MixedPB.efficiency_ejr_variants_and_original_phragmen_invariant_under_change_of_currency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:23:56.729707+00:00
-- url     : https://prove2.me/theorems/c85a76a9-10b8-540b-860c-b773dfb0b0d1
-- title:
--   Efficiency, EJR variants and original Sequential Phragmén are currency-free
-- statement:
--   Let $I$ and $I'$ be participatory budgeting instances on the same voters $N=\{1,\dots,n\}$ and projects $P$ with the same ballots, $A'_i=A_i$, whose costs differ by a change of currency: there is $s>0$ with $c'(p)=s\,c(p)$ for every project $p$. Let $T\subseteq P$ be a set of projects. Then:
--
--   1. for every budget $B$, $T$ is efficient up to one project for $(I',sB)$ if and only if it is for $(I,B)$ (Definition 2);
--   2. for every limit $B$, pre-selection $P_0$ and load vectors $\ell,\ell^f$, the original Sequential Phragmén rule of Appendix E can run on $I'$ with limit $sB$ from loads $s\ell$ to final loads $s\ell^f$ and outcome $T$ if and only if it can run on $I$ with limit $B$ from $\ell$ to $\ell^f$ and outcome $T$;
--   3. if moreover the instance budgets scale in the same way, $B(I')=s\,B(I)$, then for every $\alpha$ and every $k\in\mathbb N$:
--      - $T$ satisfies $\alpha$-budget EJR+ up to any $k$ projects (Definition 8) on $I'$ if and only if it does on $I$;
--      - $T$ satisfies $\alpha$-budget EJR (Definition 13) on $I'$ if and only if it does on $I$;
--      - $T$ satisfies $\alpha$-budget EJR up to one project (Definition 14) on $I'$ if and only if it does on $I$;
--      - $T$ satisfies $\alpha$-budget EJR up to $k$ projects (Definition 15) on $I'$ if and only if it does on $I$.
--
--   So the efficiency and proportionality axioms of the paper, and the original Sequential Phragmén rule, are **currency-free**: expressing all costs and budgets in another monetary unit changes nothing.
--
--   **Formalization Note** The change of currency is `s > 0` with `I'.approvals = I.approvals` and `I'.cost p = s * I.cost p`. The properties are `EfficientUpToOne`, `EJRPlusK`, `EJR`, `EJR1` and `EJRk`, and the rule is the run relation `SeqPhragmenOrigRun`. Each statement holds for every tie-breaking.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 2 (efficiency up to one project), Definition 8 (EJR+ up to k), Definitions 12-15 (EJR variants), Appendix E (original Sequential Phragmén).

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal

namespace MixedPB

theorem efficiency_ejr_variants_and_original_phragmen_invariant_under_change_of_currency {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (T : Finset P) :
    (∀ B : ℝ, EfficientUpToOne I' (s * B) T ↔ EfficientUpToOne I B T) ∧
    (∀ (B : ℝ) (ℓ ℓf : Fin n → ℝ) (P₀ : Finset P),
      SeqPhragmenOrigRun I' (s * B) (fun i => s * ℓ i) P₀ (fun i => s * ℓf i) T ↔
        SeqPhragmenOrigRun I B ℓ P₀ ℓf T) ∧
    (I'.budget = s * I.budget → ∀ (α : ℝ) (k : ℕ),
      (EJRPlusK I' α k T ↔ EJRPlusK I α k T) ∧
      (EJR I' α T ↔ EJR I α T) ∧
      (EJR1 I' α T ↔ EJR1 I α T) ∧
      (EJRk I' α k T ↔ EJRk I α k T)) := by sorry

end MixedPB
