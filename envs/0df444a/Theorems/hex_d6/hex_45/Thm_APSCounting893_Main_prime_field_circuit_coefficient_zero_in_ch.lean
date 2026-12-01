-- Prove2me | Theorems.hex_d6.hex_45.Thm_APSCounting893_Main_prime_field_circuit_coefficient_zero_in_ch
-- name    : APSCounting893.Main.prime_field_circuit_coefficient_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:24:47.684332+00:00
-- url     : https://prove2.me/theorems/d6450972-ddac-5d17-97d0-1c320b6ee87f
-- title:
--   One Counting Hierarchy language for actual prime-field circuit coefficient zeros
-- statement:
--   There is one total language L in the Counting Hierarchy, at one fixed level, which decides coefficient vanishing for every valid division-free arithmetic circuit C over a binary prime field, every output o, and every addressed exponent vector e:
--   $$
--   L(\operatorname{pair}(\operatorname{query}(C,o,e),\operatorname{bits}(p)))
--   \quad\Longleftrightarrow\quad
--   [X^e]\,C_{\mathbb F_p,o}=0.
--   $$
--   The circuit query delimits the circuit/output prefix before the list of exponents. The number of input variables is at most the length of that prefix. The prime p, circuit, output, and exponents are all inputs to the same language. There is no restriction on characteristic relative to degrees and no expanded polynomial-size promise. This supplies actual coefficient-zero access for prime-field inputs to the resultant and trailing-coefficient algorithms.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed p. 49 (PDF p. 51), https://arxiv.org/pdf/2602.17904: integer lifting followed by exact integer recovery and reduction modulo the binary characteristic. Succinct circuit coefficient access in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 6.4 and Remark 6.7, printed pp. 25–27.

import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.prime_field_circuit_coefficient_zero_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) (hp:p.Prime) (n : ℕ) (C : ArithmeticCircuit n)
        (o : Fin C.outputs.length) (e : Fin n →₀ ℕ),
        ValidCircuit (primeCoefficientPresentation p hp) C →
        (∀ g∈C.gates,match g with | .div _ _=>False | _=>True) →
        n≤(C.encode++(C.outputs[o]).bits).length →
        (L (pairWord (frame (C.encode++(C.outputs[o]).bits)++
          encodeList encodeNat (List.ofFn (fun i=>e i))) p.bits) ↔
          (circuitPolynomials (primeCoefficientPresentation p hp) C o).coeff e=0) := by sorry
