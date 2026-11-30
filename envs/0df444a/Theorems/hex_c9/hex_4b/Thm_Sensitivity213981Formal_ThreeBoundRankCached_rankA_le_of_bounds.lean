-- Prove2me | Theorems.hex_c9.hex_4b.Thm_Sensitivity213981Formal_ThreeBoundRankCached_rankA_le_of_bounds
-- name    : Sensitivity213981Formal.ThreeBoundRankCached.rankA_le_of_bounds
-- status  : Proved
-- author  : @yousofy
-- created : 2026-10-26T20:27:48.767721+00:00
-- url     : https://prove2.me/theorems/c94b95bf-0e7e-43cb-8849-0482aa7dbe83
-- title:
--   rank A le of bounds — Boolean sensitivity certificate
-- statement:
--   The following universally quantified assertion holds for the finite sets, Boolean families, tournament data, and profile coordinates defined in the imported interfaces. Each binder specifies the domain of its variable, and bracketed conditions specify finite or ordered structures.
--
--   $$
--   \forall n:\mathbb N,\quad \forall v:\operatorname{FullProfile.Profile}\bigl(n\bigr),\quad \forall \mathit{caps}:\operatorname{Numeric.Caps},\quad \forall \mathit{perfect}:\mathbb N,\quad \forall \mathit{records}:\operatorname{List}(\operatorname{List}(\mathbb N)),\quad \forall a:\operatorname{RankNumeric.Entry},\quad \forall c:\operatorname{RankNumeric.Entry},\quad \forall \mathit{bound}:\mathbb N,\quad \bigl(\forall \mathit{xs}:\operatorname{List}(\mathbb N),\quad \bigl(\mathit{xs}\in \mathit{records}\Longrightarrow \bigl(\bigl(\operatorname{RankNumeric.recordAllowed}\bigl(n, \mathit{caps}, a, c, \operatorname{Numeric.recordOfList}\bigl(\mathit{xs}\bigr)\bigr) = \mathsf{true}\bigr)\Longrightarrow \forall e:\mathbb N,\quad \bigl(\bigl(e \le \operatorname{Numeric.recordOfList}\bigl(\mathit{xs}, 11\bigr)\bigr)\Longrightarrow \bigl(\operatorname{Expr.eval}\bigl(v, \operatorname{RankNumeric.recordCost}\bigl(n, \mathit{caps}, \mathit{perfect}, a, c, \operatorname{Numeric.recordOfList}\bigl(\mathit{xs}\bigr), e\bigr)\bigr) \le \mathit{bound}\bigr)\bigr)\bigr)\bigr)\Longrightarrow \bigl(\operatorname{Expr.eval}\bigl(v, \operatorname{RankNumeric.rankAExpr}\bigl(n, \mathit{caps}, \mathit{perfect}, \mathit{records}, a, c\bigr)\bigr) \le \mathit{bound}\bigr)\bigr)
--   $$
--
--   Here $\mathbb B=\{\mathsf{false},\mathsf{true}\}$; $\mathcal P_{\mathrm{fin}}(X)$ denotes the finite subsets of $X$. Named functions and predicates refer to their definitions in the cited source. This result supplies the corresponding rank A le of bounds step in the verified $22$-level sensitivity construction.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; RankCachedEvaluator.lean, lines 167–182.

import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_ba.hex_95.Def_Sensitivity213981Formal_RankCachedEvaluator
import Definitions.hex_08.hex_01.Def_Sensitivity213981Formal_Supplement_NumericExpressions
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem Sensitivity213981Formal.ThreeBoundRankCached.rankA_le_of_bounds :
∀ (n : Nat) (v : Sensitivity213981Formal.ThreeBoundFullProfile.Profile n)
  (caps : Sensitivity213981Formal.ThreeBoundNumeric.Caps) (perfect : Nat) (records : List.{0} (List.{0} Nat))
  (a c : Sensitivity213981Formal.ThreeBoundRankNumeric.Entry) (bound : Nat)
  (h :
    ∀ (xs : List.{0} Nat),
      @Membership.mem.{0, 0} (List.{0} Nat) (List.{0} (List.{0} Nat)) (@List.instMembership.{0} (List.{0} Nat)) records
          xs →
        @Eq.{1} Bool
            (Sensitivity213981Formal.ThreeBoundRankNumeric.recordAllowed n caps a c
              (Sensitivity213981Formal.ThreeBoundNumeric.recordOfList xs))
            Bool.true →
          ∀ (e : Nat),
            @LE.le.{0} Nat instLENat e
                (Sensitivity213981Formal.ThreeBoundNumeric.recordOfList xs
                  (@OfNat.ofNat.{0} Nat (nat_lit 11) (instOfNatNat (nat_lit 11)))) →
              @LE.le.{0} Nat instLENat
                (@Sensitivity213981Formal.ThreeBoundNumeric.Expr.eval n v
                  (Sensitivity213981Formal.ThreeBoundRankNumeric.recordCost n caps perfect a c
                    (Sensitivity213981Formal.ThreeBoundNumeric.recordOfList xs) e))
                bound),
  @LE.le.{0} Nat instLENat
    (@Sensitivity213981Formal.ThreeBoundNumeric.Expr.eval n v
      (Sensitivity213981Formal.ThreeBoundRankNumeric.rankAExpr n caps perfect records a c))
    bound := by sorry
