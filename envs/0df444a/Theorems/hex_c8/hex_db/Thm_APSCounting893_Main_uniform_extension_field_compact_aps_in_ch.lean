-- Prove2me | Theorems.hex_c8.hex_db.Thm_APSCounting893_Main_uniform_extension_field_compact_aps_in_ch
-- name    : APSCounting893.Main.uniform_extension_field_compact_aps_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:13:51.299026+00:00
-- url     : https://prove2.me/theorems/c8db86a0-b5f7-53cc-b324-d25b4f68759f
-- title:
--   Uniform APS upper bound over number fields and finite fields
-- statement:
--   There is one total language $L$ at one fixed level of the Counting Hierarchy deciding APS for every valid division-free circuit over every presented number field and finite field, under the compact-arity condition
--   $$
--   n\le g+1.
--   $$
--   Here $n$ is the nominal input arity and $g$ is the circuit gate count. Coefficient fields use their irreducible defining polynomial and power-basis coordinates; finite-field characteristics are binary inputs.
--
--   For every such presentation $P$ and valid circuit $C$,
--   $$
--   L(0\,\Vert\,\operatorname{encode}(P)\,\Vert\,\operatorname{encode}(C))
--   \iff 0\in\overline{F_C(\overline{k}^{\,n})}^{\,\mathrm{Zar}},
--   $$
--   where $\overline{k}$ is the actual algebraic closure of the presented coefficient field. The language, hierarchy level and machines precede all presentations and circuits. There is no separability hypothesis, lower characteristic bound, expanded-degree bound or coefficient-height promise.
--
--   The ordinary rational presentation is excluded because its uniform upper bound is a separate proved component. The already proved native variable compression and division removal supply this compact division-free interface for arbitrary original circuits.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3 and Remark 6.7, printed pp. 3 and 27; the compact-arity and division-free interface uses the mission proved active-variable and division-removal reductions. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_extension_field_compact_aps_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        P ≠ CoefficientPresentation.rational →
        n ≤ C.gates.length+1 → ValidCircuit P C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        (L ([false]++P.encode++C.encode) ↔
          PolynomialAPS P (circuitPolynomials P C)) := by sorry
