-- Prove2me | Theorems.hex_73.hex_f7.Thm_APSCounting893_Main_binary_power_circuit_correctness
-- name    : APSCounting893.Main.binary_power_circuit_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:31:54.612438+00:00
-- url     : https://prove2.me/theorems/73f71e07-5764-599f-83f7-e07b43d08f67
-- title:
--   Repeated squaring preserves arithmetic DAG semantics with linear gate overhead
-- statement:
--   Fix any supported coefficient presentation $P$ and a division-free arithmetic DAG prefix with $g$ gates. Suppose its actual fraction-field evaluation is the coefficient embedding of a polynomial value array of length $g$. Let existing accumulator and base wires have polynomial values $a$ and $b$, and let $w$ be any little-endian binary word with value $e$.
--
--   The shared repeated-squaring constructor extends this prefix to a well-evaluated DAG. Its polynomial value array extends the old array unchanged, its final accumulator has value
--   $$
--   a\,b^e,
--   $$
--   and its gate count satisfies
--   $$
--   g_{\mathrm{new}}\le g+2|w|.
--   $$
--   The new value-array length equals the new gate count. The conclusions use the actual circuit fraction-field semantics and hold uniformly for rational, number-field and finite-field presentations. Empty exponent words and noncanonical leading-zero padding are included.
--
--   This verifies the shared exponentiation step in the sparse-to-circuit conversion used in the proof of Theorem 1.3.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remarks 1.4–1.6 and proof of Theorem 1.3 (sparse binary exponents by repeated squaring), printed pp. 3 and 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_50.hex_08.Def_APSCounting893_Main_BinaryPowerCircuitBuilder
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.binary_power_circuit_correctness {n : ℕ} (P : CoefficientPresentation)
    (bits : List Bool) (gs : List (ArithmeticGate n))
    (values : List (MvPolynomial (Fin n) P.Field)) (a b : ℕ)
    (x y : MvPolynomial (Fin n) P.Field)
    (hRun : circuitValues P ⟨gs,[]⟩=
      some (values.map (algebraMap _ (CircuitFunctionField P n))))
    (hNoDiv : ∀ g∈gs, match g with | .div _ _ => False | _ => True)
    (hLen : values.length=gs.length) (ha : values[a]?=some x) (hb : values[b]?=some y) :
    ∃ out : List (MvPolynomial (Fin n) P.Field),
      circuitValues P ⟨(compileBinaryPowers bits gs a b).1,[]⟩=
        some (out.map (algebraMap _ (CircuitFunctionField P n))) ∧
      values <+: out ∧ out.length=(compileBinaryPowers bits gs a b).1.length ∧
      out[(compileBinaryPowers bits gs a b).2]?=some (x*y^ofBits bits) ∧
      (compileBinaryPowers bits gs a b).1.length ≤ gs.length+2*bits.length := by sorry
