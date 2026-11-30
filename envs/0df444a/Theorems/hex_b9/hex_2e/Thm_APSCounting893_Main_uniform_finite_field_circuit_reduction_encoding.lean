-- Prove2me | Theorems.hex_b9.hex_2e.Thm_APSCounting893_Main_uniform_finite_field_circuit_reduction_encoding
-- name    : APSCounting893.Main.uniform_finite_field_circuit_reduction_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:15:17.822157+00:00
-- url     : https://prove2.me/theorems/b92ec766-bc08-5a33-8756-ce22479b30c3
-- title:
--   One polynomial-time machine builds the finite-field APS reduction word
-- statement:
--   There is one total word function h, computed by an actual uniform multitape Turing machine in polynomial time, with the following guarantee. For every prime p, every irreducible $f\in\mathbb F_p[T]$, and every n-input arithmetic circuit C with
--   $$
--   n\le |C.\mathrm{gates}|+1,
--   $$
--   one has
--   $$
--   h(\operatorname{enc}_{\mathrm{circuit}}(\mathbb F_p[T]/(f),C))
--   =
--   \operatorname{enc}_{\mathrm{circuit}}
--   (\mathbb F_p[T]/(T),\operatorname{finiteFieldAPSReductionCircuit}(f,C)).
--   $$
--   The source and target are the exact tagged binary encodings in the mission. The machine and polynomial resource bounds are independent of p, the defining polynomial and the circuit. No semantic circuit validity or division-free promise is required for this encoding equality; those promises are used by the separate APS correctness theorem.
--
--   The converter reads the characteristic and coefficient list from the field presentation, retains the shared coefficient lift, writes the fixed prime-field presentation, and forms the weighted output circuit. Large arities and the pole-control exponent remain in binary, with physical circuit lengths used for bounded loops. Thus no expansion of an exponentially large degree is performed.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remarks 1.4–1.6, printed p. 3; input circuit/formal-degree discussion, printed p. 15; Remark 6.7, printed p. 27, finite-field representations. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed p. 50 (PDF page 52), represented finite-field root parameters. https://arxiv.org/pdf/2602.17904. This is the exact uniform encoding implementation of the separately proved concrete weighted finite-field coefficient reduction.

import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_finite_field_circuit_reduction_encoding :
    ∃ h : Word → Word,ComputableTidilyInPolyTime h encBits encBits ∧
      ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
        (n : ℕ) (C : ArithmeticCircuit n),n≤C.gates.length+1 →
        h ([false]++(CoefficientPresentation.finite p hp f hf).encode++C.encode)=
          [false]++(primeCoefficientPresentation p hp).encode++(finiteFieldAPSReductionCircuit f C).encode := by sorry
