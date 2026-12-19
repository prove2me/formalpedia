-- Prove2me | Theorems.hex_b5.hex_29.Thm_MixedPB_efficiency_ejr_variants_and_original_phragmen_anonymous
-- name    : MixedPB.efficiency_ejr_variants_and_original_phragmen_anonymous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:21:16.351315+00:00
-- url     : https://prove2.me/theorems/b529bde8-b9dd-5379-84db-b30ee678ffb6
-- title:
--   Efficiency, EJR variants and original Sequential Phragmén are anonymous
-- statement:
--   Let $I$ and $I'$ be participatory budgeting instances on the same voters $N=\{1,\dots,n\}$ and the same project set $P$ that differ only by a renaming of the voters. That is, there is a permutation $\tau$ of $N$ with $A'_i=A_{\tau(i)}$ for every voter $i$, and the projects have the same costs, $c'=c$. Let $T\subseteq P$ be a set of projects. Then:
--
--   1. for every budget $B$, $T$ is efficient up to one project for $(I',B)$ if and only if it is for $(I,B)$ (Definition 2);
--   2. if the original Sequential Phragmén rule of Appendix E, run on $I$ with limit $B$ from loads $(\ell_i)$ and pre-selection $P_0$, can end with final loads $(\ell^f_i)$ and outcome $T$, then on $I'$, started from the permuted loads $(\ell_{\tau(i)})$, it can end with the permuted final loads $(\ell^f_{\tau(i)})$ and the same outcome $T$;
--   3. if the instances have the same total budget, $B(I')=B(I)$, then for every $\alpha$ and every $k\in\mathbb N$, each of the following properties of $T$ on $I$ implies the same property of $T$ on $I'$:
--      - $\alpha$-budget EJR+ up to any $k$ projects (Definition 8);
--      - $\alpha$-budget EJR (Definition 13);
--      - $\alpha$-budget EJR up to one project (Definition 14);
--      - $\alpha$-budget EJR up to $k$ projects (Definition 15).
--
--   So all the efficiency and proportionality axioms of the paper, and the original Sequential Phragmén rule, are **anonymous**: they treat voters only through their ballots, never through their names. Applying item 3 to $\tau^{-1}$ gives the converse implications.
--
--   **Formalization Note** The renaming is `τ : Fin n ≃ Fin n` with `I'.approvals i = I.approvals (τ i)` and `I'.cost = I.cost`. The properties are `EfficientUpToOne`, `EJRPlusK`, `EJR`, `EJR1` and `EJRk`, and the rule is the run relation `SeqPhragmenOrigRun`. Each statement holds for every tie-breaking.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 2 (efficiency up to one project), Definition 8 (EJR+ up to k), Definitions 12-15 (EJR variants), Appendix E (original Sequential Phragmén).

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal

namespace MixedPB

theorem efficiency_ejr_variants_and_original_phragmen_anonymous {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (T : Finset P) :
    (∀ B : ℝ, EfficientUpToOne I' B T ↔ EfficientUpToOne I B T) ∧
    (∀ (B : ℝ) (ℓ ℓf : Fin n → ℝ) (P₀ : Finset P), SeqPhragmenOrigRun I B ℓ P₀ ℓf T →
      SeqPhragmenOrigRun I' B (fun i => ℓ (τ i)) P₀ (fun i => ℓf (τ i)) T) ∧
    (I'.budget = I.budget → ∀ (α : ℝ) (k : ℕ),
      (EJRPlusK I α k T → EJRPlusK I' α k T) ∧
      (EJR I α T → EJR I' α T) ∧
      (EJR1 I α T → EJR1 I' α T) ∧
      (EJRk I α k T → EJRk I' α k T)) := by sorry

end MixedPB
