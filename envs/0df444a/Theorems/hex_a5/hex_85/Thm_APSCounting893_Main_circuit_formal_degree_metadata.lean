-- Prove2me | Theorems.hex_a5.hex_85.Thm_APSCounting893_Main_circuit_formal_degree_metadata
-- name    : APSCounting893.Main.circuit_formal_degree_metadata
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:59:11.469146+00:00
-- url     : https://prove2.me/theorems/a58562f3-0b4b-5142-96fb-c4ee73b7f65b
-- title:
--   Ordinary polynomial-time computation of circuit formal degrees
-- statement:
--   There are uniform ordinary polynomial-time machines which, from the raw binary circuit data, compute the formal-degree list, query a positive output-degree bound and compute a common exponential bound. For every arithmetic circuit $C$ and output index $j$, their outputs satisfy
--   $$D(C)=\operatorname{formalDegrees}(C),\qquad q(C,j)=\max(1,\operatorname{formalDegree}(C_j)),$$
--   $$q(C,j)\le B(C),\qquad B(C)=2^{g+1},$$
--   where $g$ is the number of gates. Formal degree is one at variables and zero at constants, the maximum of predecessor degrees at addition and subtraction, and their sum at multiplication. The recorded convention also uses the maximum at division gates; polynomial degree bounds are used downstream only on division-free inputs.
--
--   The machines operate on raw circuit data and are total, including malformed predecessor indices. The correctness identities hold on the raw representation of every circuit. These machines supply the binary degree metadata needed for the source's homogenization procedure.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 3.4, printed p. 15 (PDF p. 15), formal-degree computation by maximum and sum; Section 6.1, printed p. 24 (PDF p. 24), formal degrees chosen before homogenization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the degree-metadata computation used by Theorem 6.4.

import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.circuit_formal_degree_metadata :
    ∃ (degrees : RawCircuit → List ℕ) (output : RawCircuit × ℕ → ℕ)
      (bound : RawCircuit → ℕ),
      ComputableTidilyInPolyTime degrees encRawCircuit (encList encNat) ∧
      ComputableTidilyInPolyTime output (encPair encRawCircuit encNat) encNat ∧
      ComputableTidilyInPolyTime bound encRawCircuit encNat ∧
      (∀ q,bound q=2^(q.2.1.length+1)) ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),
        degrees C.raw=formalDegrees C ∧
        (∀ j : Fin C.outputs.length,output (C.raw,j.val)=max 1 (outputFormalDegree C j)) ∧
        (∀ j : Fin C.outputs.length,output (C.raw,j.val) ≤ bound C.raw) := by sorry
