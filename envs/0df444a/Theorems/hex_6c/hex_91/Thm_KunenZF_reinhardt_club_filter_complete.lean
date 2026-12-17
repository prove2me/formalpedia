-- Prove2me | Theorems.hex_6c.hex_91.Thm_KunenZF_reinhardt_club_filter_complete
-- name    : KunenZF.reinhardt_club_filter_complete
-- status  : Proved
-- author  : @teargosling
-- created : 2026-12-17T06:19:32.242794+00:00
-- url     : https://prove2.me/theorems/6c914532-2b50-5174-8cc0-99a4361d848d
-- title:
--   Club-filter completeness on regular cardinals from a Reinhardt embedding in pure $\mathrm{ZF}(j)$
-- statement:
--   Let $M$ be a nonempty model of $\mathrm{ZF}(j)$ carrying a nontrivial elementary embedding $j : V \to V$ over pure $\{\in\}$-formulas (`M ⊨ KunenZF.reinhardtTheory`), with no Axiom of Choice or Dependent Choice assumed. Then for every ordinal $\kappa$ in $M$, there exists an uncountable ordinal $\theta_0 > \kappa$ such that for every uncountable ordinal $\delta$ of cofinality at least $\theta_0$ (in particular, for every regular cardinal $\delta \ge \theta_0$), the closed unbounded filter on $\delta$ is $\kappa^+$-complete: whenever $A = \langle B_\xi \mid \xi < \kappa \rangle$ is a $\kappa$-indexed family of sets each containing a club subset of $\delta$, there exists a club $E \subseteq \delta$ contained in every $B_\xi$ ($\xi < \kappa$).
--
--   This formalizes Theorem 3.3 of Goldberg (2021) in pure $\mathrm{ZF}(j)$, recovering one of the primary combinatorial consequences of the Axiom of Choice for sufficiently large regular cardinals without assuming Choice.
--
--   **Formalization Note:** Formulated entirely over the existing semantic predicates `IsOrdZ`, `IsOmegaZ`, `HasCfGtZ`, `IsClubZ`, `SubZ`, and `PairInZ` in `Definitions.Def_KunenZF_stationary` and `Definitions.Def_KunenZF_critical`.
-- source:
--   Gabriel Goldberg, Measurable cardinals and choiceless axioms, 2021, arXiv:2106.05916v3, Theorem 3.1, Corollary 3.2, and Theorem 3.3, pp. 2 and 12-13, https://arxiv.org/abs/2106.05916.

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Definitions.hex_b0.hex_75.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

theorem reinhardt_club_filter_complete {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ κ : M, IsOrdZ κ →
      ∃ θ₀ : M,
        IsOrdZ θ₀ ∧
        MemZ κ θ₀ ∧
        (∃ w : M, IsOmegaZ w ∧ MemZ w θ₀) ∧
        ∀ δ : M,
          IsOrdZ δ →
          (∃ w : M, IsOmegaZ w ∧ MemZ w δ) →
          (∀ α : M, MemZ α θ₀ → HasCfGtZ δ α) →
          ∀ A : M,
            (∀ ξ : M, MemZ ξ κ → ∃ B : M, PairInZ A ξ B ∧ ∃ C : M, IsClubZ C δ ∧ SubZ C B) →
            (∀ ξ B₁ B₂ : M, MemZ ξ κ → PairInZ A ξ B₁ → PairInZ A ξ B₂ → B₁ = B₂) →
            ∃ E : M,
              IsClubZ E δ ∧
              ∀ ξ B : M, MemZ ξ κ → PairInZ A ξ B → SubZ E B := by
  sorry

end KunenZF
