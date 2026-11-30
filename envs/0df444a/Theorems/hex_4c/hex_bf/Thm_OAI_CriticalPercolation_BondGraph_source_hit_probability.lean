-- Prove2me | Theorems.hex_4c.hex_bf.Thm_OAI_CriticalPercolation_BondGraph_source_hit_probability
-- name    : OAI.CriticalPercolation.BondGraph.source_hit_probability
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-10T17:20:55.170895+00:00
-- url     : https://prove2.me/theorems/4cbf23cb-0050-4f90-a747-834530685950
-- title:
--   OAI.CriticalPercolation.BondGraph.source_hit_probability: intermediate lemma from OpenAI, No percolation at criticality on quasi-transitive graphs (result family 213)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.CriticalPercolation.BondGraph.no_percolation_at_criticality`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *No percolation at criticality on quasi-transitive graphs (result family 213)*, OpenAI Math Release, September 24, 2026, result family 213, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.CriticalPercolation.BondGraph.source_hit_probability` of [lean/OAI/Probability/CriticalPercolation/Gluing/SourceConnectivity.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/CriticalPercolation/Gluing/SourceConnectivity.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.CriticalPercolation.BondGraph`, with `open Set Function MeasureTheory ProbabilityTheory`, `open scoped Classical ENNReal`):
--
--   ```lean
--   lemma source_hit_probability [Countable V] [Countable E] (A T : Set V)
--       (q : (E⊕A) → unitInterval) (hq : ∀ a : A, q (Sum.inr a)=1) :
--       BernoulliProduct.law q ((G.withSource A).hitEvent none (some '' T))=
--         BernoulliProduct.law (fun b => q (Sum.inl b)) (G.seedHitEvent A T)
--   ```
--
--   **Definitions.** The statement is written with `OAI.CriticalPercolation.BernoulliProduct.law`, `OAI.CriticalPercolation.BondGraph.hitEvent`, `OAI.CriticalPercolation.BondGraph.seedHitEvent` and `OAI.CriticalPercolation.BondGraph.withSource` (definitions bundle `OAIQ228B000` of this split); `OAI.CriticalPercolation.BondGraph` (the published bundle `Def_CriticalPercolation`).
--
--   **Used by.** The proofs of `OAI.CriticalPercolation.BondGraph.approximate_moves_contradiction` and `OAI.CriticalPercolation.BondGraph.root_corridor_miss` of this split import it.
-- source:
--   OpenAI, No percolation at criticality on quasi-transitive graphs (result family 213), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 213; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/No-percolation-at-criticality-on-quasi-transitive-graphs-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/CriticalPercolation/Gluing/SourceConnectivity.lean (declaration OAI.CriticalPercolation.BondGraph.source_hit_probability)

import Mathlib
import Definitions.hex_a4.hex_0e.Def_CriticalPercolation
import Definitions.hex_58.hex_33.Def_OAIQ228B000

section

attribute [-instance] _root_.OAI.CriticalPercolation.BondGraph.instGroupAut _root_.OAI.CriticalPercolation.BondGraph.instMulActionAut _root_.OAI.CriticalPercolation.BondGraph.law_probability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open Set Function MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace CriticalPercolation.BondGraph
variable {V E : Type*} (G : BondGraph V E)

lemma source_hit_probability [Countable V] [Countable E] (A T : Set V)
    (q : (E⊕A) → unitInterval) (hq : ∀ a : A, q (Sum.inr a)=1) :
    BernoulliProduct.law q ((G.withSource A).hitEvent none (some '' T))=
      BernoulliProduct.law (fun b => q (Sum.inl b)) (G.seedHitEvent A T) := by
  sorry

end CriticalPercolation.BondGraph
end
end
end

end OAI
end
