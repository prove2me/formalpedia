-- Prove2me | Theorems.hex_68.hex_c4.Thm_Sensitivity213981Formal_ThreeBoundEndpoint22Records_converted_correct
-- name    : Sensitivity213981Formal.ThreeBoundEndpoint22Records.converted_correct
-- status  : Proved
-- author  : @yousofy
-- created : 2026-10-27T00:07:44.097625+00:00
-- url     : https://prove2.me/theorems/68c4cc9d-d815-40d0-8ff7-4032f0e20ee0
-- title:
--   converted correct — Boolean sensitivity certificate
-- statement:
--   The following universally quantified assertion holds for the finite sets, Boolean families, tournament data, and profile coordinates defined in the imported interfaces. Each binder specifies the domain of its variable, and bracketed conditions specify finite or ordered structures.
--
--   $$
--   \forall \mathit{key}:\mathbb N,\quad \bigl(\bigl(\mathit{key} < \operatorname{Endpoint22Records.keyCount}\bigr)\Longrightarrow \operatorname{RankCached.ConvertedOK}\bigl(\operatorname{Ordinary5591.numericCaps}, 14, \operatorname{Endpoint22Records.staticRow}\bigl(\mathit{key}\bigr), \operatorname{Endpoint22Records.convertedValues}\bigl(\mathit{key}\bigr)\bigr)\bigr)
--   $$
--
--   Here $\mathbb B=\{\mathsf{false},\mathsf{true}\}$; $\mathcal P_{\mathrm{fin}}(X)$ denotes the finite subsets of $X$. Named functions and predicates refer to their definitions in the cited source. This result supplies the corresponding converted correct step in the verified $22$-level sensitivity construction.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; Endpoint22ConvertedComplete.lean, lines 169–172.

import Definitions.hex_21.hex_89.Def_Sensitivity213981Formal_ClosureCertificate
import Definitions.hex_53.hex_e7.Def_Sensitivity213981Formal_Endpoint22SummaryData
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_af.hex_27.Def_Sensitivity213981Formal_RankSummarizedConverted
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

theorem Sensitivity213981Formal.ThreeBoundEndpoint22Records.converted_correct :
∀ (key : Nat) (hk : @LT.lt.{0} Nat instLTNat key Sensitivity213981Formal.ThreeBoundEndpoint22Records.keyCount),
  Sensitivity213981Formal.ThreeBoundRankCached.ConvertedOK Sensitivity213981Formal.ThreeBoundOrdinary5591.numericCaps
    (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))
    (Sensitivity213981Formal.ThreeBoundEndpoint22Records.staticRow key)
    (Sensitivity213981Formal.ThreeBoundEndpoint22Records.convertedValues key) := by sorry
