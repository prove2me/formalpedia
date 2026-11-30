-- Prove2me | Theorems.hex_93.hex_03.Thm_MSCAlg_parse_exists
-- name    : MSCAlg.parse_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:48.737138+00:00
-- url     : https://prove2.me/theorems/9303daba-f5ef-5c57-8383-60861eaf9ff8
-- title:
--   Polynomial-time parser of the instance encoding
-- statement:
--   Polynomial-time parsing of the input encoding.
--
--   There is a function $\mathrm{parse}$ from symbol words to raw list data that is computable in polynomial time. It inverts the serialization: for every instance $\Phi$ with all vertices active and every $\varepsilon\in\mathbb Q$,
--
--   $$
--   \mathrm{parse}(\langle\Phi,\varepsilon\rangle)=\mathrm{raw}(\Phi,\varepsilon),
--   $$
--
--   where $\langle\Phi,\varepsilon\rangle$ is the input encoding (sizes, labels, sorted edge list with interaction matrices, field vectors, then $\varepsilon$) and $\mathrm{raw}(\Phi,\varepsilon)$ collects $(n,q)$, the field rows, the edge tables and $\varepsilon$.
-- source:
--   Li–Yang, Spatial Mixing and Deterministic Approximate Counting of Multi-spin Systems beyond Bounded Degree Graphs, proof of Theorem 1.4 (pp. 17-18)

import Definitions.hex_2e.hex_76.Def_MultiSpinCounting_Positive_MSCAlgDefs
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT.Bridge

theorem parse_exists : ∃ parseIn : List Sym → RawIn, Poly parseIn ∧
    ∀ {n q : ℕ} (Φ : Instance n q ℚ), Φ.active = Finset.univ → ∀ ε : ℚ,
      parseIn (inputEncoding Φ ε) = rawOf Φ ε := by sorry

end MSCAlg
