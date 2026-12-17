-- Prove2me | Theorems.hex_9f.hex_02.Thm_KunenZF_reinhardt_even_odd_periodicity
-- name    : KunenZF.reinhardt_even_odd_periodicity
-- status  : Proved
-- author  : @teargosling
-- created : 2026-12-17T07:15:48.890395+00:00
-- url     : https://prove2.me/theorems/9f021467-7393-58e9-a7ce-ceb83a487721
-- title:
--   Even-odd periodicity, generator absence, and regular cardinals in $(\theta_{\varepsilon+2}, \theta_{\varepsilon+3})$ in pure $\mathrm{ZF}(j)$
-- statement:
--   Let $M$ be a nonempty model of $\mathrm{ZF}(j)$ carrying a nontrivial elementary embedding $j : V \to V$ over pure $\{\in\}$-formulas (`M ⊨ KunenZF.reinhardtTheory`), with no Axiom of Choice or Dependent Choice assumed. Let $\varepsilon$ be an infinite even ordinal fixed by $j$, with $v = V_\varepsilon$ and $v_1 = V_{\varepsilon + 1}$. Then:
--
--   1. Cofinality at even ranks: for every $c \in V_\varepsilon$, there exist $a, b \in V_\varepsilon$ such that $c$ belongs to the Quine-Rosser flat-coded family $(j(a) \mid j(b))$.
--   2. Canonical extension at odd ranks: $j \upharpoonright V_{\varepsilon + 1} = (j \upharpoonright V_\varepsilon)^+$, meaning that for every $X \in V_{\varepsilon + 1}$ and every $c$, $c \in j(X)$ holds if and only if there exist $a, b \in V_\varepsilon$ with $(a \mid b) \subseteq X$ and $c \in (j(a) \mid j(b))$.
--   3. Absence of generators and sparsity of regular cardinals in $(\theta_{\varepsilon + 2}, \theta_{\varepsilon + 3})$: whenever $\varepsilon > \operatorname{crit}(j)$, letting $v_2 = V_{\varepsilon + 2}$, $\theta_2 = \Theta(V_{\varepsilon + 1}) = \theta_{\varepsilon + 2}$, and $\theta_3 = \Theta(V_{\varepsilon + 2}) = \theta_{\varepsilon + 3}$, every ordinal $\nu < j(\delta)$ (for $\delta < \theta_3$) equals $j(g)(\beta)$ for some $\alpha < \theta_2$, $\beta < j(\alpha)$, and $g : \alpha \to \delta$. Consequently, the set $R$ of regular cardinals strictly between $\theta_2$ and $\theta_3$ injects into an ordinal $\tau < \operatorname{crit}(j)$.
--
--   This formalizes Theorem 3.10 of Goldberg and Schlutzenberg (2020) together with Corollaries 3.11-3.12, Theorem 3.13, Lemma 4.4, and Theorem 4.2 of Goldberg (2020) in pure $\mathrm{ZF}(j)$ without Choice or internal satisfaction.
--
--   **Formalization Note:** Stated purely over the semantic predicates in `Definitions.Def_KunenZF_stationary`, `Definitions.Def_KunenZF_critical`, and `Definitions.Def_KunenZF_periodicity`.
-- source:
--   Gabriel Goldberg and Farmer Schlutzenberg, Periodicity in the cumulative hierarchy, 2020, arXiv:2006.01103v2, Lemmas 3.8-3.9 and Theorem 3.10, pp. 13-16, https://arxiv.org/abs/2006.01103; Gabriel Goldberg, Even ordinals and the Kunen inconsistency, 2020, arXiv:2006.01084, Corollaries 3.11-3.12, Theorem 3.13, Lemma 4.4, and Theorem 4.2, pp. 13-14 and 27-29, https://arxiv.org/abs/2006.01084.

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

theorem reinhardt_even_odd_periodicity {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ ε v v₁ : M,
      IsEvenOrdZ ε →
      (∃ w : M, IsOmegaZ w ∧ (MemZ w ε ∨ w = ε)) →
      jApp ε = ε →
      IsVAtZ v ε →
      (∃ s₁ : M, IsSuccZ s₁ ε ∧ IsVAtZ v₁ s₁) →
      (∀ c : M, MemZ c v → ∃ a b : M, MemZ a v ∧ MemZ b v ∧ InFlatFamZ (jApp a) (jApp b) c) ∧
      (∀ X c : M, MemZ X v₁ →
        (MemZ c (jApp X) ↔
          ∃ a b : M, MemZ a v ∧ MemZ b v ∧
            (∀ d : M, InFlatFamZ a b d → MemZ d X) ∧
            InFlatFamZ (jApp a) (jApp b) c)) ∧
      (∀ κ₀ s₁ s₂ v₂ θ₂ θ₃ : M,
        IsCritPointJ κ₀ → MemZ κ₀ ε →
        IsSuccZ s₁ ε → IsSuccZ s₂ s₁ → IsVAtZ v₂ s₂ →
        IsThetaZ θ₂ v₁ → IsThetaZ θ₃ v₂ →
        (∀ δ ν : M, MemZ δ θ₃ → MemZ ν (jApp δ) →
          ∃ α β g : M, MemZ α θ₂ ∧ MemZ β (jApp α) ∧ IsFunZ g α δ ∧ PairInZ (jApp g) β ν) ∧
        (∃ R τ : M,
          (∀ δ : M, MemZ δ R ↔ MemZ θ₂ δ ∧ MemZ δ θ₃ ∧ IsRegularCardZ δ) ∧
          MemZ τ κ₀ ∧ InjectsZ R τ)) := by
  sorry

end KunenZF
