-- Prove2me | Theorems.hex_bf.hex_7d.Thm_MIPRE_Halting_B_below
-- name    : MIPRE.Halting.B_below
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-15T19:37:38.536923+00:00
-- url     : https://prove2.me/theorems/bf7d5b77-1588-4644-bbeb-3c1f9d041685
-- title:
--   Below a level where the search branch fires while $M$ has not halted, every level of the recursion is in the class $B$
-- statement:
--   Setting of the paper-route halting reduction: a gap-preserving compression $G$ with constant $C_0$ and bounding polynomial $\mathrm{bound}$; an efficient universal machine $U$; a clocked universal machine $UT$; a search program $S'$; a machine $M$ and $\lambda \in \mathbb N$; $\mathcal V^{\mathrm{halt}}$ = `Vhalt G U UT S' M lam` the halting verifier (`accepts_iff`). Standing hypotheses: (hb) $\mathcal V^{\mathrm{halt}}$ is $\lambda$-bounded (`IsBounded lam`: for every $n \ge 2$ the sampler's dimension is at most $n^\lambda$ and the sampler and the decider halt within cost $n^\lambda(|d|+1)^\lambda$ on every input $(n, d)$; and the description length is at most $\lambda$); (hpoly) $\mathrm{bound}(n + \lambda) \le n^\lambda$ for every $n \ge 2$. Levels: $\mathrm{lv}(0) = C := \max(C_0, 2)$, $\mathrm{lv}(j+1) = 2^{\mathrm{lv}(j)}$. Branch 1 fires at level $n$ (`branch1 M n`) when $M$ halts on the empty input within cost $\mathrm{size}(n)$, the binary length of $n$; branch 2 fires (`branch2 G U UT S' M lam n`) when the search program `searchP S' lam (dec …)` does. The class $B$ at level $n$ (`B G U UT S' M lam n`) is $\mathrm{val}^*(\mathcal V^{\mathrm{halt}}_n, n^\lambda) \le \tfrac12$, with $\mathrm{val}^*(\mathcal V_n, T)$ the quantum value of the $n$-th game with answers of length at most $T$.
--
--   Let $j_0 \in \mathbb N$ be such that branch 1 does not fire at level $\mathrm{lv}(j_0)$ and branch 2 does. Then
--
--   $$ \forall i\, j \in \mathbb N,\qquad j + i = j_0 \implies \mathrm{val}^*\bigl(\mathcal V^{\mathrm{halt}}_{\mathrm{lv}(j)},\ \mathrm{lv}(j)^{\lambda}\bigr) \le \tfrac12 , $$
--
--   i.e. every level $\mathrm{lv}(j)$ with $j \le j_0$ is in $B$. In the module docstring's words: branch 2 puts $\mathrm{lv}(j_0)$ in $B$ outright, and the soundness clause of compression carries $B$ down one level wherever neither branch fires.
--
--   **Formalization Note**. The theorem is `MIPRE.Halting.B_below`; its signature, in order, is $G$, $U$, $UT$ (explicit), $S'$ (implicit), $M$, $\lambda$, `hb`, `hpoly`, `j₀`, `hnot : ¬ branch1 M (lv G j₀)`, `hfire : branch2 G U UT S' M lam (lv G j₀)`, with conclusion `∀ i j, j + i = j₀ → B G U UT S' M lam (lv G j)`; the section's hypotheses `hS'` and `hsem` are omitted here. `branch1`, `branch2` are the tests `(evalWithin … .nil (Nat.size n)).isSome = true`; `B` unfolds to `(Vhalt G U UT S' M lam).valStar n (n ^ lam) ≤ 1 / 2` in $\mathbb R$, with `valStar n T = quantumValue (V.game n T)`.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Halting/Paper/Induction.lean#L261-L283; internal lemma of the formalization of blueprint thm:halting (the paper's form, at a fixed level)

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Computability.Halting
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_bd.hex_92.Def_MIPRE_Foundations_ValueApprox_RawInt
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_11.hex_6e.Def_MIPRE_Foundations_ValueApprox
import Definitions.hex_f3.hex_eb.Def_MIPRE_Foundations_ValueApprox_Cayley
import Definitions.hex_8e.hex_81.Def_MIPRE_Foundations_ValueApprox_Projective
import Definitions.hex_42.hex_a2.Def_MIPRE_Foundations_ValueApprox_Gaussian
import Definitions.hex_db.hex_b0.Def_MIPRE_Foundations_ValueApprox_Norms
import Definitions.hex_a5.hex_27.Def_MIPRE_Foundations_ValueApprox_Dense
import Definitions.hex_2c.hex_96.Def_MIPRE_Foundations_ValueApprox_Strategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_e1.hex_3c.Def_MIPRE_HaltingGameValue
import Definitions.hex_a8.hex_f0.Def_MIPRE_Foundations_GameDescription
import Definitions.hex_6e.hex_c5.Def_MIPRE_Foundations_ValueApprox_RawStrategy
import Definitions.hex_52.hex_ca.Def_MIPRE_Foundations_ValueApprox_RawSemantics
import Definitions.hex_d9.hex_4b.Def_MIPRE_Foundations_ValueApprox_RawComplete
import Definitions.hex_6e.hex_e8.Def_MIPRE_Foundations_ValueApprox_RawPrimrec
import Definitions.hex_92.hex_c4.Def_MIPRE_Foundations_ValueApprox_RE
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec
import Definitions.hex_4a.hex_af.Def_MIPRE_Foundations_Cost_FromPartrec_B
import Definitions.hex_e9.hex_c9.Def_MIPRE_Foundations_Cost_Partrec
import Definitions.hex_46.hex_3e.Def_MIPRE_Foundations_Cost_Partrec_B
import Definitions.hex_f6.hex_12.Def_MIPRE_Foundations_Cost_Semidecide
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_74.hex_ed.Def_MIPRE_Foundations_Halting_Freeze
import Definitions.hex_ac.hex_3b.Def_MIPRE_Foundations_Halting_Classes
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_87.hex_02.Def_MIPRE_Foundations_Cost_Numeric
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_72.hex_40.Def_MIPRE_Foundations_Halting_Wrapper
import Definitions.hex_99.hex_d6.Def_MIPRE_Foundations_Halting_Enumerate
import Definitions.hex_84.hex_6c.Def_MIPRE_Foundations_Cost_BoundedEval
import Definitions.hex_d2.hex_ed.Def_MIPRE_Foundations_Halting_Tabulate
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_Cost_BitQuery
import Definitions.hex_bb.hex_f0.Def_MIPRE_Foundations_Cost_Succinct
import Definitions.hex_3a.hex_08.Def_MIPRE_Foundations_Cost_Clocked
import Definitions.hex_f8.hex_90.Def_MIPRE_Foundations_Cost_Threshold
import Definitions.hex_c5.hex_03.Def_MIPRE_Foundations_Compression
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_58.hex_0b.Def_MIPRE_Foundations_Cost_ManyOne
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_ce.hex_78.Def_MIPRE_Foundations_Halting_CostBudget
import Definitions.hex_b6.hex_03.Def_MIPRE_Foundations_Halting_Instantiation
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_13.hex_e8.Def_MIPRE_Foundations_Halting_Semidecider
import Definitions.hex_33.hex_7c.Def_MIPRE_Foundations_Halting_WrapperCost
import Definitions.hex_e5.hex_2b.Def_MIPRE_Foundations_Halting_Strings
import Definitions.hex_f8.hex_66.Def_MIPRE_Foundations_Halting_Reduction
import Definitions.hex_eb.hex_2d.Def_MIPRE_Foundations_Halting_Compressor
import Definitions.hex_54.hex_aa.Def_MIPRE_Foundations_Halting_Paper_TabulateL
import Definitions.hex_99.hex_e9.Def_MIPRE_Foundations_Halting_Paper_Decider
import Definitions.hex_e4.hex_fe.Def_MIPRE_Foundations_Halting_Paper_Induction

open MIPRE
open MIPRE.Halting
open MIPRE.Cost MIPRE.Cost.Prog
variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)
variable {S' : Prog} (hS' : S'.WellScoped 1)
  (hsem : ∀ x : BitStr, Halts S' (encode x) ↔
    (1 : ℝ) / 2 < quantumValue (tabL G U x (C G)).game)
  (M : Prog) (lam : ℕ)
  (hb : (Vhalt G U UT S' M lam).IsBounded lam)
  (hpoly : ∀ n, 2 ≤ n → G.bound.eval (n + lam) ≤ n ^ lam)
include hS' hsem hb hpoly
omit hS' hsem

theorem MIPRE.Halting.B_below (j₀ : ℕ) (hnot : ¬ branch1 M (lv G j₀))
    (hfire : branch2 G U UT S' M lam (lv G j₀)) :
    ∀ i j, j + i = j₀ → B G U UT S' M lam (lv G j) := by sorry
