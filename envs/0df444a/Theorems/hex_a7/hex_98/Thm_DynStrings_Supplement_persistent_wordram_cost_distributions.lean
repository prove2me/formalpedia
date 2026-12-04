-- Prove2me | Theorems.hex_a7.hex_98.Thm_DynStrings_Supplement_persistent_wordram_cost_distributions
-- name    : DynStrings.Supplement.persistent_wordram_cost_distributions
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T20:08:23.677994+00:00
-- url     : https://prove2.me/theorems/a798935a-396a-5c2c-a142-dcd3cbca2e49
-- title:
--   Persistent strings — word-RAM construction and cost distributions
-- statement:
--   Implement the persistent operations of §6.1 in the published word-RAM model. The program family is fixed before the word size, execution, and failure parameter. It is correct for every admissible, well-formed sequence, every initialization of unallocated memory, and every coin sequence, and it declares orders with the static random-order law.
--
--   1. At a state with live collection $W$, require that resident allocation is measurable and bounded pointwise by $A(1+D_W+H_W)$ for a universal constant $A$. The execution-specific charge $H_W$ has the same distribution as the weight of the union of live grammars in the static random-order model.
--   2. For every $C\ge1$, choose $M$ uniformly over the admissible executions. For every fixed operation other than deletion, both time and transient space meet $M$ times the bound in Theorem 6.1 with failure probability at most $\eta$. Retrieval and equality also meet their deterministic bounds.
--   3. For a fixed deletion of $X$ leaving $\mathcal C$, let $t_{\mathrm{del}}=(1+\delta(X\mid\mathcal C))\tau(|X|,\eta)$. Both costs satisfy
--   $$
--   \max(\mathrm{time},\mathrm{transient})\le M(t_{\mathrm{del}}+Q_X)
--   $$
--   except on an event of outer measure at most $\eta/2$. The execution-specific charge $Q_X$ has the same distribution as the exclusive grammar weight $G(X\mid\mathcal C)$ under the declared static orders. Here $\eta$ is in the range $2^{-w^C}\le\eta<1$.
--
--   This isolates the machine construction and accounting in the proof of Theorem 6.1. The deletion statement retains the actual exclusive grammar cost, so a static tail bound can be applied separately.
-- source:
--   Duyster, Kociumaka, Komlós, Optimal Dynamic Strings in Compressed Space, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=57, §§7, 9–10 and §11.2, especially Lemma 7.4 (static distribution), Lemmas 7.2–7.3 and 7.5, 9.5–9.6, 10.1–10.2, 10.14 and Equation (15).

import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps
import Definitions.hex_b3.hex_15.Def_DynStrings_Novelty

open MeasureTheory ProbabilityTheory

namespace DynStrings.Supplement
open DynStrings

/-- Word-RAM construction and cost accounting for the persistent string data structure.
The envelopes are stated for execution-specific grammar charges. Their laws agree with the
respective static grammar weights, as in the snapshot lemma. -/
theorem persistent_wordram_cost_distributions :
    ∃ D : DataStructure,
      (∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
        Admissible w σ → ∀ ω : Coins,
          (initState D junk ω).isSome ∧
          ∀ (s : ℕ) (o : Op), σ[s]? = some o →
            ∃ r, opResult D junk σ ω s = some r ∧ AnswerOK D σ r o) ∧
      IsRandomOrders coinLaw (fun k ω => D.orders ω k) ∧
      (∃ A : ℝ, 0 < A ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ s ≤ σ.length,
            AEMeasurable (fun ω => resident D junk σ ω s) coinLaw ∧
            ∃ g : Coins → ENNReal,
              IdentDistrib g (fun ω => (unionSize D σ s ω : ENNReal)) coinLaw coinLaw ∧
              ∀ ω, resident D junk σ ω s ≤
                ENNReal.ofReal A * (1 + ENNReal.ofReal (DColl (coll σ s)) + g ω)) ∧
      ∀ C : ℝ, 1 ≤ C → ∃ M : ℝ, 0 < M ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ η : ℝ, (2 : ℝ) ^ (-((w : ℝ) ^ C)) ≤ η → η < 1 →
            ∀ (s : ℕ) (o : Op), σ[s]? = some o →
              ((∀ x, o = .delete x →
                ∃ g : Coins → ENNReal,
                  IdentDistrib g (fun ω => (Grel (D.orders ω) (str σ x) (coll σ (s + 1)) : ENNReal))
                    coinLaw coinLaw ∧
                  coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) + ENNReal.ofReal M * g ω <
                    max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤
                    ENNReal.ofReal (η / 2)) ∧
              ((∀ x, o ≠ .delete x) →
                coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) <
                  max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤ ENNReal.ofReal η) ∧
              (∀ x, o = .get x → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal (M * (1 + (str σ x).length)) ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal (M * lg (str σ x).length)) ∧
              (∀ x y, o = .equal x y → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal M ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal M)) := by sorry

end DynStrings.Supplement
