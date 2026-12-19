-- Prove2me | Theorems.hex_5a.hex_74.Thm_ProperEqExtensive_PLS_bcircuit_compiler
-- name    : ProperEqExtensive.PLS.bcircuit_compiler
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:44:00.083715+00:00
-- url     : https://prove2.me/theorems/5a740a4a-ce98-57f1-8aca-2845243e4e0d
-- title:
--   Uniform compilation of polynomial-time functions into LocalOpt circuits
-- statement:
--   Every polynomial-time computable function on bit strings can be compiled uniformly, and in polynomial time, into Boolean circuits of the form used by the $\mathsf{PLS}$-complete problem LocalOpt.
--
--   Let $h:\{0,1\}^*\to\{0,1\}^*$ be computable in polynomial time by a multitape Turing machine. Then there is a polynomial-time computable map $G$ with the following property. For every parameter string $s$ and all lengths $n,\ell$, the output
--
--   $$
--   G\big(\langle s,1^n,1^\ell\rangle\big)
--   $$
--
--   is the code of a Boolean circuit $C$ (gates: constants, inputs, $\wedge$, $\vee$, $\neg$, in topological order) such that:
--
--   1. $C$ has $n$ inputs and $\ell$ outputs and is well formed;
--   2. for every $v\in\{0,1\}^n$, the output $C(v)$ is the first $\ell$ bits of $h(\langle s,v\rangle)$, padded with $0$ when $h(\langle s,v\rangle)$ is shorter.
--
--   Here $\langle\cdot,\cdot\rangle$ is the self-delimiting tuple code (each component written with a unary length prefix).
--
--   This is the uniform circuit-compilation step behind every membership proof in $\mathsf{PLS}$ that reduces to LocalOpt, including Theorem 5.7(3). The successor and value functions of a local search are described as polynomial-time algorithms with the instance as parameter $s$; the reduction then writes down their circuits $S,V:\{0,1\}^n\to\{0,1\}^n$ by evaluating $G$.
--
--   **Formalization Note** Machines are Complexitylib multitape Turing machines (`ComputableInPolyTime` with the identity bit encoding); circuits are `ProperEqExtensive.BCircuit` with code `encBCircuit`; the tuple code is `AMRangeAvoid.Characterization.tupleCode`. The proof translates the platform's uniform circuit compiler `AMRangeAvoid.Characterization.Aux.circuit_compiler` (Cook–Levin tableau), keeping its generator in the multitape model so that it composes with the mission's reductions.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) (PDF pp. 17-18; PLS = search problems reducible to LocalOpt, Fearnley et al. 2023 as cited there); standard tableau construction (Cook 1971; Ladner 1975). Formal route via AMRangeAvoid.Characterization.Aux.circuit_compiler.

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Definitions.hex_7b.hex_15.Def_AMRangeAvoid_Characterization_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List

namespace ProperEqExtensive.PLS

theorem bcircuit_compiler (h : List Bool → List Bool)
    (hh : Turing.MultiTapeTM.ComputableInPolyTime h Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits) :
    ∃ G : List Bool → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime G Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits ∧
      ∀ (s : List Bool) (n ol : ℕ), ∃ C : ProperEqExtensive.BCircuit,
        G (AMRangeAvoid.Characterization.tupleCode
            [s, List.replicate n true, List.replicate ol true]) = ProperEqExtensive.encBCircuit C ∧
        C.HasShape n ol ∧
        ∀ v : List Bool, v.length = n →
          C.run v = List.ofFn (fun i : Fin ol =>
            (h (AMRangeAvoid.Characterization.tupleCode [s, v])).getD i false) := by sorry

end ProperEqExtensive.PLS
