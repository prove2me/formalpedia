-- Prove2me | Theorems.hex_60.hex_27.Thm_APSCounting893_Main_uniform_compact_prime_field_aps_in_ch
-- name    : APSCounting893.Main.uniform_compact_prime_field_aps_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:18:39.729969+00:00
-- url     : https://prove2.me/theorems/6027ca31-e6d2-5ced-9d7c-4b10cdc9ff7e
-- title:
--   One Counting Hierarchy language for compact prime-field APS circuits
-- statement:
--   There is one total binary language L in the Counting Hierarchy with the following guarantee. For every prime p given in binary, present the prime field by $Q_p=\mathbb F_p[T]/(T)$. For every valid division-free n-input circuit C over this actual field with
--   $$
--   n\le |C.\mathrm{gates}|+1,
--   $$
--   one has
--   $$
--   L(\operatorname{enc}_{\mathrm{circuit}}(Q_p,C))
--   \iff
--   \operatorname{APS}_{Q_p}(C).
--   $$
--   APS uses the origin in the Zariski closure of the polynomial image over the actual algebraic closure of Q_p. The one language, one fixed hierarchy level and actual uniform machine are independent of p, C and the input length. Invalid words and failed semantic promises place no constraints on L.
--
--   No characteristic lower bound, separability assumption on the polynomial map, expanded-degree promise or bound on approximate inputs is imposed. This is the compact prime-field specialization of the finite-field APS upper bound; the verified weighted circuit reduction connects every presented finite extension to this target.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3, printed p. 3, and Remark 6.7, printed p. 27, specialized to prime coefficient fields; Sections 5–6 provide the resultant and uniform computation proof. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the remaining prime-field decision target after the independently proved concrete reduction and uniform encoding reduction eliminate finite-extension coefficients. The compact-arity interface is the existing preprocessing condition and imposes no degree or characteristic bound.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_compact_prime_field_aps_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) (hp : p.Prime) (n : ℕ) (C : ArithmeticCircuit n),
        n≤C.gates.length+1 → ValidCircuit (primeCoefficientPresentation p hp) C →
        (∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) →
        (L ([false]++(primeCoefficientPresentation p hp).encode++C.encode) ↔
          PolynomialAPS (primeCoefficientPresentation p hp)
            (circuitPolynomials (primeCoefficientPresentation p hp) C)) := by sorry
