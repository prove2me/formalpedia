-- Prove2me | Theorems.hex_4d.hex_62.Thm_KunenZF_reinhardt_critical_seq_measurable
-- name    : KunenZF.reinhardt_critical_seq_measurable
-- status  : Proved
-- author  : @teargosling
-- created : 2026-11-28T07:31:06.015738+00:00
-- url     : https://prove2.me/theorems/4d62b9a8-b014-5fe3-ae0f-1d06c125e797
-- title:
--   Critical sequence, measurability, and choiceless strong inaccessibility from a Reinhardt embedding in $\mathrm{ZF}(j)$
-- statement:
--   Let $M$ be a nonempty model of $\mathrm{ZF}(j)$ equipped with a nontrivial elementary embedding $j : V \to V$ over pure $\{\in\}$-formulas (`M ⊨ KunenZF.reinhardtTheory`), with no Axiom of Choice or Dependent Choice assumed. Then inside $M$ there exist the least inductive set $\omega$, the critical point $\kappa_0 = \operatorname{crit}(j)$, the critical sequence $\mathrm{seq} = \langle \kappa_n : n \in \omega \rangle$ defined by $\kappa_{n+1} = j(\kappa_n)$, and the critical supremum $\lambda = \kappa_\omega(j) = \bigcup_{n \in \omega} \kappa_n$ satisfying
--
--   $$\kappa_0 < \kappa_1 < \cdots < \kappa_n < \cdots < \lambda = j(\lambda), \qquad j \upharpoonright V_{\kappa_0} = \mathrm{id}_{V_{\kappa_0}},$$
--
--   such that every term $\kappa_n$ ($n \in \omega$) is an infinite regular cardinal, strongly inaccessible in the choiceless $\mathrm{ZF}$ sense (every function $f : V_\alpha \to \kappa_n$ for $\alpha < \kappa_n$ is bounded below $\kappa_n$), and measurable (carrying a nonprincipal $\kappa_n$-complete normal ultrafilter in $M$), while $\lambda$ is a cardinal of countable cofinality and is the least ordinal fixed point of $j$ strictly above $\kappa_0$.
--
--   This theorem establishes the core choiceless structural package of a Reinhardt embedding in pure $\mathrm{ZF}(j)$, providing the reusable foundation for downstream investigations of the Kunen inconsistency without Choice, rank-to-rank periodicity, and choiceless large cardinal combinatorics.
--
--   **Formalization Note:** All semantic predicates (`IsCritSeqJ`, `jApp`, `IsVAtZ`, `IsRegularCardZ`, `IsInaccessibleZ`, `IsMeasurableZ`) are defined in `Definitions.Def_KunenZF_critical` on top of `Definitions.Def_KunenZF_stationary` and `Definitions.Def_KunenZF_theory`. The nonemptiness assumption `[Nonempty M]` excludes the vacuous empty model `PEmpty`.
-- source:
--   Joel David Hamkins, Greg Kirmayer, and Norman Lewis Perlmutter, Generalizations of the Kunen inconsistency, Annals of Pure and Applied Logic 163 (2012), no. 12, 1872-1890, Lemma 4(2), https://arxiv.org/abs/1106.1951; Gabriel Goldberg and Farmer Schlutzenberg, Periodicity in the cumulative hierarchy, J. Eur. Math. Soc. (2024), Section 1, pp. 2-3 and footnotes 4-5, https://arxiv.org/abs/2006.01103; Farmer Schlutzenberg, Reinhardt cardinals and iterates of V, Section 1.1, p. 3, https://arxiv.org/abs/2002.01215; Gabriel Goldberg, Even ordinals and the Kunen inconsistency, Definition 1.1, p. 2, https://arxiv.org/abs/2006.01084; Akihiro Kanamori, The Higher Infinite: Large Cardinals in Set Theory from Their Beginnings (2nd ed., Springer, 2009), Proposition 5.1 (pp. 45-46), Theorem 5.6 (pp. 49-50), Proposition 5.7(a) (p. 50), normality discussion (pp. 52-54), and Section 23, Theorem 23.12 (pp. 319-320).

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Definitions.hex_b0.hex_75.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

theorem reinhardt_critical_seq_measurable {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∃ w seq κ₀ lam : M,
      IsCritSeqJ w seq κ₀ lam ∧
      MemZ κ₀ (jApp κ₀) ∧
      (∀ v x : M, IsVAtZ v κ₀ → MemZ x v → jApp x = x) ∧
      (∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n →
        PairInZ seq n y₁ → PairInZ seq s y₂ → MemZ y₁ y₂) ∧
      (∀ n y : M, MemZ n w → PairInZ seq n y →
        IsRegularCardZ y ∧ IsInaccessibleZ y ∧ IsMeasurableZ y) ∧
      IsCardZ lam ∧
      IsCofOmegaZ lam ∧
      jApp lam = lam ∧
      (∀ α : M, IsOrdZ α → MemZ κ₀ α → jApp α = α → SubZ lam α) := by
  sorry

end KunenZF
