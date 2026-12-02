-- Prove2me | Theorems.hex_c0.hex_ba.Thm_APSCounting893_Main_common_degree_sampled_circuit_coefficient_nodes
-- name    : APSCounting893.Main.common_degree_sampled_circuit_coefficient_nodes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T08:17:12.139977+00:00
-- url     : https://prove2.me/theorems/c0baa065-cc76-53dc-ba09-96cd7f3a8c00
-- title:
--   Uniform circuit coefficient nodes with arbitrary appended parameter-coordinate data
-- statement:
--   There is one fixed-level Counting Hierarchy natural-number oracle with uniformly exponential output bit length, positive rational-node denominators, and a polynomial-time coefficient-query map with the following guarantee. Let $C$ be a valid division-free rational circuit in $n$ variables with $n\le|\operatorname{enc}(C)|$, let $x$ be its encoding followed by any encoded finite list of integers, and let $o$ be an output. Set $B=2^{|C.\mathrm{gates}|+1}+2$. For every binary coefficient index $t$, the query returns
--   $$
--   [X_1^{e_1}\cdots X_n^{e_n}]\,f_o,
--   \qquad e_i=\left\lfloor t/B^{i-1}\right\rfloor\bmod B.
--   $$
--   The same oracle and query map work for every appended list; in particular that list can hold power-basis coordinates for finite-field sample parameters. No image-dimension or reduced-map hypothesis is imposed on the circuit.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, uniform coefficient access in Theorem 6.4 and its gate-interpolation construction, printed pp. 25–26; finite-field power-basis input and sampling in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_eb.hex_96.Def_APSCounting893_Main_CoefficientSourceData
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.common_degree_sampled_circuit_coefficient_nodes :
    ∃ (F : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × ℕ) → Word),
      AtCHLevel 18765 (NaturalBitLanguage F) ∧
      (∀ z,(F z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive F ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (o : Fin C.outputs.length) (t : ℕ),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        n ≤ C.encode.length →
        rationalNodeValue F (source (C.encode++encodeList encodeInt xs,(o.val,t))) =
          (circuitPolynomials .rational C o).coeff
            (Finsupp.equivFunOnFinite.symm
              (fun i : Fin n => t/(2^(C.gates.length+1)+2)^i.val%(2^(C.gates.length+1)+2))) := by sorry
