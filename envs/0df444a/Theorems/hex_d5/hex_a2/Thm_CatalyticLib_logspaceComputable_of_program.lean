-- Prove2me | Theorems.hex_d5.hex_a2.Thm_CatalyticLib_logspaceComputable_of_program
-- name    : CatalyticLib.logspaceComputable_of_program
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T16:42:55.720074+00:00
-- url     : https://prove2.me/theorems/d5a24eeb-f01b-5ef5-9108-24e61e36f9bb
-- title:
--   A register program of logarithmic width computes a logspace-computable function
-- statement:
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$. The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output.
--
--   Let $f$ be a function on bit strings, $R\ge1$ a number of registers, $c\ge1$ and $q$ constants, and $P$ a program with $R$ registers. Suppose that on every input $x$, run at width $c\,\ell(|x|)$ from its initial state with an empty catalytic tape, $P$ halts within $(|x|+2)^q$ steps with output $f(x)$. Then $f$ is logspace computable.
--
--   This is the bridge from register programs, which are convenient to write, to the machine-level notion of a logspace transducer; it is the platform's compiler for register programs applied with an empty catalytic tape.
-- source:
--   Standard simulation lemmas used to prove closure under logspace reductions (composition by recomputation); no single source. Stated for the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CatalyticLib

/-- A register program with registers of logarithmic width, run with an empty catalytic tape
in polynomial time, computes a logspace-computable function. -/
theorem logspaceComputable_of_program (f : List Bool → List Bool) (R c q : ℕ)
    (hR : 1 ≤ R) (hc : 1 ≤ c) (P : CatalyticMatching.Impl.Prog R)
    (h : ∀ x : List Bool, ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
      CatalyticMatching.Impl.Exec x (c * CatalyticMatching.General.logBudget x.length) P
        (CatalyticMatching.Impl.initSt x []) s' t ∧
      s'.out = f x ∧ t ≤ (x.length + 2) ^ q) :
    LogspaceComputable f
 := by sorry

end CatalyticLib
