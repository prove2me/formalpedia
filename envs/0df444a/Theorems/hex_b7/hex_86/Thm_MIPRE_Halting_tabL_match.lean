-- Prove2me | Theorems.hex_b7.hex_86.Thm_MIPRE_Halting_tabL_match
-- name    : MIPRE.Halting.tabL_match
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-15T19:38:35.997336+00:00
-- url     : https://prove2.me/theorems/b786fd0b-6ae3-4295-a1b7-d75f26077cab
-- title:
--   The tabulation `tabL` matches the doubled game of the verifier the string denotes, up to relabelings of questions and answers
-- statement:
--   Fix a gap-preserving compression $G$ and an efficient universal machine $U$. A bit string $x$ denotes the verifier $\mathcal V_x$ = `Vof G U x`: the compressed sampler at the string's own parameter $\lambda_x$ = `descLam x`, with the decider datum the string carries, wrapped in the question-length check. Its $n$-th game has questions $\mathbb F_2^{s(n)}$ and, with the answer cut $T$ = `ansBound G x n` = $\mathrm{bound}(n + \lambda_x)$, answers $\mathrm{Answers}(T)$, the bit strings of length at most $T$. The doubled game $\mathcal V_x^{\mathrm{dbl}}$ = `(Vof G U x).doubledGame n T` plays on $\mathrm{Bool} \times \mathbb F_2^{s(n)}$: Alice's questions are tagged $\mathtt{false}$ and Bob's $\mathtt{true}$; a pair of an Alice question and a Bob question has the sampler's probability and the decider's verdict, every other pair of tags weight $0$ and rejection. The tabulation `tabL G U x n` is the `GameData` describing that game with the decider budgeted from $\lambda_x$, and `(tabL G U x n).game` the two-player game it describes, on questions $\mathrm{Fin}(n_X + 1)$ and answers $\mathrm{Fin}(n_A + 1)$, with distribution $\mu$ and Boolean decision predicate $D$.
--
--   Assume (hb) `(Vof G U x).IsBounded (descLam x)`, that the verifier the string denotes is bounded by the string's own parameter, and (hn) $2 \le n$. Then
--
--   $$ \exists\, e_X : \mathrm{Fin}(n_X + 1) \simeq \mathrm{Bool} \times \mathbb F_2^{s(n)},\ \exists\, e_A : \mathrm{Fin}(n_A + 1) \simeq \mathrm{Answers}(T):\quad \bigl(\forall i\, j,\ \mu_{\mathrm{tabL}}(i, j) = \mu_{\mathcal V_x^{\mathrm{dbl}}}(e_X i, e_X j)\bigr) \wedge \bigl(\forall i\, j\, k\, l,\ D_{\mathrm{tabL}}(i, j, k, l) = D_{\mathcal V_x^{\mathrm{dbl}}}(e_X i, e_X j, e_A k, e_A l)\bigr). $$
--
--   So the tabulated game is the doubled game of $\mathcal V_x$ up to a bijective relabeling of each alphabet, on every string whose verifier is bounded by its own parameter, at every level $n \ge 2$. It is the input to the value agreement `tabL_value` (the quantum value of the tabulation equals $\mathrm{val}^*(\mathcal V_x, n, T)$), on which the semidecider of the search branch rests.
--
--   **Formalization Note**. The theorem is `MIPRE.Halting.tabL_match`, with $G$, $U$ explicit and hypotheses `hb : (Vof G U x).IsBounded (descLam x)`, `hn : 2 ≤ n`. The $\mu$ clause is an equality of real numbers and the $D$ clause one of Booleans, `game.D` of a `GameData` rejecting unequal answers at equal questions whatever its table holds.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Halting/Paper/TabulateL.lean#L344-L371; internal lemma of the tabulation of the halting reduction along the paper's route (the game the search branch of the paper-route decider tests)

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
import Definitions.hex_b6.hex_03.Def_MIPRE_Foundations_Halting_Instantiation
import Definitions.hex_54.hex_aa.Def_MIPRE_Foundations_Halting_Paper_TabulateL

open MIPRE
open MIPRE.Halting
open MIPRE.Cost
open HaltingGameValue (GameData)
variable (G : GapCompression) (U : UniversalMachine)

theorem MIPRE.Halting.tabL_match (x : BitStr) (n : ℕ) (hb : (Vof G U x).IsBounded (descLam x)) (hn : 2 ≤ n) :
    ∃ (eX : Fin ((tabL G U x n).nX + 1) ≃ Bool × (Vof G U x).Questions n)
      (eA : Fin ((tabL G U x n).nA + 1) ≃ Verifier.Answers (ansBound G x n)),
      (∀ i j, (tabL G U x n).game.μ i j
        = ((Vof G U x).doubledGame n (ansBound G x n)).μ (eX i) (eX j)) ∧
      (∀ i j k l, (tabL G U x n).game.D i j k l
        = ((Vof G U x).doubledGame n (ansBound G x n)).D (eX i) (eX j) (eA k) (eA l)) := by sorry
