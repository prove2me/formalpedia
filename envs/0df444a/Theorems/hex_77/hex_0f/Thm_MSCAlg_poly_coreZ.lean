-- Prove2me | Theorems.hex_77.hex_0f.Thm_MSCAlg_poly_coreZ
-- name    : MSCAlg.poly_coreZ
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:48.647249+00:00
-- url     : https://prove2.me/theorems/770fe04d-db23-5e2f-a136-1933d3f22a2a
-- title:
--   Polynomial time of the counting program
-- statement:
--   Polynomial running time of the counting program.
--
--   For fixed $q$, $c_R$, $c_P$, the map
--
--   $$
--   (\mathrm{raw},\ \mathrm{pad})\longmapsto \mathrm{coreZ}_{q,c_R,c_P}(\mathrm{raw},|\mathrm{pad}|)
--   $$
--
--   is computable in polynomial time in the OAI `Automatic.Poly` calculus. Here `raw` is the list data of an instance (fields, edge tables, $\varepsilon$) and `pad` is a padding budget given in unary.
--
--   All intermediate rationals stay polynomially bounded. The ratio values are clamped to the interaction-ratio range and then rounded to $P$ bits, and the levels of the computation tree are truncated to $|\mathrm{pad}|$ entries. This is the complexity half of Theorem 1.4.
-- source:
--   Li–Yang, Spatial Mixing and Deterministic Approximate Counting of Multi-spin Systems beyond Bounded Degree Graphs, proof of Theorem 1.4 (pp. 17-18)

import Definitions.hex_2e.hex_76.Def_MultiSpinCounting_Positive_MSCAlgDefs
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem poly_coreZ (q cR cP : ℕ) :
    Poly (fun x : RawIn × List Unit => coreZ q cR cP x.1 x.2.length) := by sorry

end MSCAlg
