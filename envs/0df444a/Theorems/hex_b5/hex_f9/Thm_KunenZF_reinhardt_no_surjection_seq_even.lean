-- Prove2me | Theorems.hex_b5.hex_f9.Thm_KunenZF_reinhardt_no_surjection_seq_even
-- name    : KunenZF.reinhardt_no_surjection_seq_even
-- status  : Proved
-- author  : @teargosling
-- created : 2026-12-17T07:15:33.72471+00:00
-- url     : https://prove2.me/theorems/b5f97f60-0707-5121-aafe-4243067f9d2c
-- title:
--   No $\theta_{\varepsilon+2}$-sequence of partial surjections from $V_{\varepsilon+1}$ in pure $\mathrm{ZF}(j)$
-- statement:
--   Let $M$ be a nonempty model of $\mathrm{ZF}(j)$ carrying a nontrivial elementary embedding $j : V \to V$ over pure $\{\in\}$-formulas (`M ⊨ KunenZF.reinhardtTheory`), with no Axiom of Choice or Dependent Choice assumed. Let $\varepsilon > \operatorname{crit}(j)$ be an even ordinal fixed by $j$, let $v_1 = V_{\varepsilon + 1}$, and let $\theta = \Theta(V_{\varepsilon + 1}) = \theta_{\varepsilon + 2}$ be the least ordinal admitting no partial surjection from $V_{\varepsilon + 1}$. Then there is no $\theta$-indexed sequence $F = \langle f_\alpha \mid \alpha < \theta \rangle$ in $M$ such that each $f_\alpha$ is a partial surjection from $V_{\varepsilon + 1}$ onto $\alpha$.
--
--   This formalizes Theorem 3.32 of Goldberg (2020) in pure $\mathrm{ZF}(j)$ and crosses the $\Sigma_1$-$V_{\lambda+3}$ barrier. The conclusion fails in $L(V_{\lambda+1})[j]$, where $j : V_{\lambda+2} \to V_{\lambda+2}$ and $\Sigma_0$-$V_{\lambda+3}$ hold, and it immediately refutes the Axiom of Choice at $V_{\varepsilon+2}$.
--
--   **Formalization Note:** Stated purely over the semantic predicates in `Definitions.Def_KunenZF_stationary`, `Definitions.Def_KunenZF_critical`, and `Definitions.Def_KunenZF_periodicity`, with no Axiom of Choice and no internal satisfaction predicate.
-- source:
--   Gabriel Goldberg, Even ordinals and the Kunen inconsistency, 2020, arXiv:2006.01084, Theorem 3.32, pp. 18-19, https://arxiv.org/abs/2006.01084.

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Definitions.hex_b0.hex_75.Def_KunenZF_critical
import Definitions.hex_72.hex_9b.Def_KunenZF_periodicity

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

theorem reinhardt_no_surjection_seq_even {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ ε v₁ θ : M,
      IsEvenOrdZ ε →
      (∃ κ₀ : M, IsCritPointJ κ₀ ∧ MemZ κ₀ ε) →
      jApp ε = ε →
      (∃ s₁ : M, IsSuccZ s₁ ε ∧ IsVAtZ v₁ s₁) →
      IsThetaZ θ v₁ →
      ¬ ∃ F : M,
        (∀ α : M, MemZ α θ → ∃ f : M, PairInZ F α f ∧ IsPartSurjZ f v₁ α) ∧
        (∀ α f₁ f₂ : M, MemZ α θ → PairInZ F α f₁ → PairInZ F α f₂ → f₁ = f₂) := by
  sorry

end KunenZF
