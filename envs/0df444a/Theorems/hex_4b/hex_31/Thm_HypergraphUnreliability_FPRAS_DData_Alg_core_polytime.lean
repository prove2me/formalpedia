-- Prove2me | Theorems.hex_4b.hex_31.Thm_HypergraphUnreliability_FPRAS_DData_Alg_core_polytime
-- name    : HypergraphUnreliability.FPRAS.DData.Alg.core_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:06:29.5372+00:00
-- url     : https://prove2.me/theorems/4b31e347-dde9-4266-aa64-c6fafa270b8c
-- title:
--   The clipped evaluator of the discrete sampler runs in polynomial time
-- statement:
--   Let $\mathrm{core}$ be the machine-friendly evaluator of the discrete sampler: on plain data $d$, a list of coins $c$ and a bound $B$ it outputs the written fraction of $\min\{1,\text{median of batch averages}\}$, where every loop is clipped by $B$ (the vertex count by $\min(n,B)$ and the batch size by $\min(S,B)$), weights are integers $W$ standing for $W/2^{Qt}$, and draws are read from $c$ in binary.
--
--   Then $\mathrm{core}$ is computable in polynomial time by a multi-tape Turing machine, when $d$ is encoded with natural numbers in binary, $c$ as itself and $B$ in unary:
--   $$\mathrm{core}\in\mathrm{FP}\quad\text{w.r.t. the encoding } ((d,c),B)\mapsto \mathrm{enc}(d)\,\|\,c\,\|\,1^B .$$
--
--   This is the polynomial running time of the deterministic phase of the sampler (§8 of the source), for arbitrary inputs.
--
--   **Formalization Note.** Stated with Complexitylib's `ComputableInPolyTime`, the encoding `encPair (encPair encRawData encBits) encUnary` and output encoding `encBits`.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §§7.4–8 (the discrete sampler and its running time).

import Mathlib
import Definitions.hex_c7.hex_e9.Def_HypergraphUnreliability_FPRAS_DiscreteAlg
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

namespace HypergraphUnreliability.FPRAS

theorem DData.Alg.core_polytime :
    Turing.MultiTapeTM.ComputableInPolyTime DData.Alg.core
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair Parse.encRawData Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBits := by sorry

end HypergraphUnreliability.FPRAS
