-- Prove2me | Theorems.hex_ab.hex_ec.Thm_DynStrings_Supplement_lemma_11_2_collection_grammar_estimates
-- name    : DynStrings.Supplement.lemma_11_2_collection_grammar_estimates
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T20:02:47.409572+00:00
-- url     : https://prove2.me/theorems/abec6536-c09b-5631-8430-f20f5fa20278
-- title:
--   Lemma 11.2(b,c) — expected and high-probability collection grammar size
-- statement:
--   Let $W$ be a finite multiset of nonempty strings fixed independently of the static random orders from §4.2. Let $g_W$ be the RLSLP weight of the union of the grammars of its members. There is an absolute constant $B>0$ such that $g_W$ is measurable up to null sets and
--   $$
--   \mathbb E[g_W]\le B D_W.
--   $$
--   For each $0<\eta<1$, the outer measure of the event $g_W>B(\delta(W)+|W|)\tau(L_W,\eta)$ is at most $\eta$. For the empty collection, $g_W=D_W=0$.
--
--   These static estimates control the grammar contribution to resident space in Theorem 6.1.
-- source:
--   Duyster, Kociumaka, Komlós, Optimal Dynamic Strings in Compressed Space, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=56, Lemma 11.2(b,c), pp.55–56, with Lemma 11.1 for the padding construction.

import Definitions.hex_1b.hex_4c.Def_DynStrings_Parse
import Definitions.hex_ac.hex_40.Def_DynStrings_Supplement_CollParams

open MeasureTheory ProbabilityTheory

namespace DynStrings.Supplement
open DynStrings

/-- Lemma 11.2(b,c), including the trivial empty collection case. -/
theorem lemma_11_2_collection_grammar_estimates :
    ∃ B : ℝ, 0 < B ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ord : ℕ → Ω → StrSym ℕ → StrSym ℕ → Prop), IsRandomOrders μ ord →
        ∀ (W : Multiset (List ℕ)), (∀ Z ∈ W, Z ≠ []) →
          let g (ω : Ω) := ∑ A ∈ W.toFinset.biUnion (fun Z => grammar (fun k => ord k ω) Z),
            StrSym.weight A
          AEMeasurable (fun ω => (g ω : ENNReal)) μ ∧
            (∫⁻ ω, (g ω : ENNReal) ∂μ) ≤ ENNReal.ofReal (B * DColl W) ∧
            ∀ η : ℝ, 0 < η → η < 1 →
              μ {ω | ENNReal.ofReal (B * ((deltaColl W + (W.card : ℝ)) * tau (LColl W) η)) <
                (g ω : ENNReal)} ≤ ENNReal.ofReal η := by sorry

end DynStrings.Supplement
