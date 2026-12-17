-- Prove2me | Theorems.hex_8a.hex_bd.Thm_KunenZF_reinhardt_wellordered_collection
-- name    : KunenZF.reinhardt_wellordered_collection
-- status  : Proved
-- author  : @teargosling
-- created : 2026-12-17T06:19:50.766557+00:00
-- url     : https://prove2.me/theorems/8abd6b38-68ad-504f-ba62-dd3f2d1ebfdd
-- title:
--   Wellordered Collection Lemma from a Reinhardt embedding in pure $\mathrm{ZF}(j)$
-- statement:
--   Let $M$ be a nonempty model of $\mathrm{ZF}(j)$ carrying a nontrivial elementary embedding $j : V \to V$ over pure $\{\in\}$-formulas (`M ⊨ KunenZF.reinhardtTheory`), with no Axiom of Choice or Dependent Choice assumed. Then for every ordinal $\kappa$ in $M$, there exist an ordinal $\eta > \kappa$, the cumulative rank $v = V_\eta$, and $u = V_{\eta + 1}$ such that for every $\kappa$-indexed sequence $S = \langle B_\alpha \mid \alpha < \kappa \rangle$ of nonempty sets in $M$, there exists a set $\sigma$ hitting every $B_\alpha$ ($\sigma \cap B_\alpha \ne \emptyset$ for all $\alpha < \kappa$) that admits both a partial surjection $p : V_\eta \rightharpoonup \sigma$ (dual Scott rank $\operatorname{scott}^*(\sigma) \le \eta$) and an injection $\sigma \hookrightarrow V_{\eta + 1}$ (Scott cardinality $|\sigma| \le |V_{\eta + 1}|$).
--
--   This formalizes Corollary 2.22 (Wellordered Collection Lemma) and Theorem 2.24 of Goldberg (2021) in pure $\mathrm{ZF}(j)$ without Choice or internal satisfaction.
--
--   **Formalization Note:** Formulated entirely over the existing semantic predicates `IsOrdZ`, `IsVAtZ`, `IsSuccZ`, `PairInZ`, and `InjectsZ` in `Definitions.Def_KunenZF_stationary` and `Definitions.Def_KunenZF_critical`.
-- source:
--   Gabriel Goldberg, Measurable cardinals and choiceless axioms, 2021, arXiv:2106.05916v3, Theorem 2.21, Corollary 2.22, Proposition 2.23, and Theorem 2.24, pp. 2 and 11-12, https://arxiv.org/abs/2106.05916.

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Definitions.hex_b0.hex_75.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

theorem reinhardt_wellordered_collection {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ κ : M, IsOrdZ κ →
      ∃ η v u : M,
        IsOrdZ η ∧
        MemZ κ η ∧
        IsVAtZ v η ∧
        (∃ sη : M, IsSuccZ sη η ∧ IsVAtZ u sη) ∧
        ∀ S : M,
          (∀ α : M, MemZ α κ → ∃ B : M, PairInZ S α B ∧ ∃ x : M, MemZ x B) →
          (∀ α B₁ B₂ : M, MemZ α κ → PairInZ S α B₁ → PairInZ S α B₂ → B₁ = B₂) →
          ∃ σ : M,
            InjectsZ σ u ∧
            (∃ p : M,
              (∀ x y₁ y₂ : M, MemZ x v → PairInZ p x y₁ → PairInZ p x y₂ → y₁ = y₂) ∧
              (∀ y : M, MemZ y σ → ∃ x : M, MemZ x v ∧ PairInZ p x y)) ∧
            ∀ α B : M, MemZ α κ → PairInZ S α B → ∃ x : M, MemZ x σ ∧ MemZ x B := by
  sorry

end KunenZF
