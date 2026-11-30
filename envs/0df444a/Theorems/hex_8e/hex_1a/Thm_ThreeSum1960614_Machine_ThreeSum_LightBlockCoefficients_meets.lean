-- Prove2me | Theorems.hex_8e.hex_1a.Thm_ThreeSum1960614_Machine_ThreeSum_LightBlockCoefficients_meets
-- name    : ThreeSum1960614.Machine.ThreeSum.LightBlockCoefficients.meets
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-10-15T06:25:43.905566+00:00
-- url     : https://prove2.me/theorems/8e1a088c-abcf-4fbf-a30f-5e5fe099a40d
-- title:
--   Constructing positional block coefficient rows
-- statement:
--   For $J$ blocks of width $L$, radix $p\ge1$, and selected occurrence map into $M$ coefficient pairs bounded by $U$, suppose the occurrence and coefficient arrays satisfy their read predicates. Under ordered output arrays and scratch, installed power and scale helpers, word and space bounds, and a call level, the program writes the exact flattened positional coefficient rows, stores the radix power table, and preserves memory below the first output array within the stated time.
--
--   This coefficient contract implements positional hashing across selected local maps without supplying an encoding oracle.
-- source:
--   https://github.com/Anchen0823/three-sum-1960614/blob/8c25c0325de5be4286413f39ca0c9278aad33f52/Submission/ThreeSum/LightBlockCoefficients.lean#L66-L208

import Aesop
import Definitions.hex_a1.hex_6e.Def_APSPSource_RemainingDefinitions
import Definitions.hex_63.hex_d0.Def_APSPSource_ThreeSumApsp_Lang_Regions
import Definitions.hex_c7.hex_e5.Def_APSPSource_ThreeSumApsp_Lang_Syntax
import Definitions.hex_2e.hex_af.Def_APSPSource_ThreeSumApsp_Util_Index
import Definitions.hex_a3.hex_9a.Def_APSPSource_ThreeSumApsp_Util_List
import Definitions.hex_10.hex_a5.Def_ThreeSum1960614_Machine_Bundle003
import Definitions.hex_85.hex_43.Def_ThreeSum1960614_Machine_Bundle004
import Definitions.hex_e7.hex_15.Def_ThreeSum1960614_Machine_Bundle005
import Definitions.hex_47.hex_e7.Def_ThreeSum1960614_Machine_Bundle006
import Definitions.hex_44.hex_54.Def_ThreeSum1960614_Machine_Bundle007
import Definitions.hex_e4.hex_ee.Def_ThreeSum1960614_Machine_Bundle008
import Definitions.hex_f5.hex_92.Def_ThreeSum1960614_Machine_Bundle009
import Definitions.hex_67.hex_0a.Def_ThreeSum1960614_Machine_Bundle010
import Definitions.hex_ca.hex_bd.Def_ThreeSum1960614_Machine_Bundle012
import Definitions.hex_9b.hex_c2.Def_ThreeSum1960614_Machine_Bundle013
import Definitions.hex_d9.hex_a2.Def_ThreeSum1962Source_Bundle01
import Definitions.hex_ed.hex_6c.Def_ThreeSum1962Source_Bundle02
import Definitions.hex_53.hex_44.Def_ThreeSum1962Source_Bundle03
import Definitions.hex_e4.hex_ca.Def_ThreeSum1962Source_Bundle04
import Definitions.hex_b5.hex_df.Def_ThreeSum1962Source_Bundle05
import Definitions.hex_a4.hex_fb.Def_ThreeSum1962Source_Bundle08
import Definitions.hex_2d.hex_62.Def_ThreeSum1962Source_Bundle10
import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Notation
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_b4.hex_37.Thm_ThreeSum1960614_Machine_Light_Ends_for
import Theorems.hex_2d.hex_eb.Thm_ThreeSum1960614_Machine_Light_Ends_pass
import Theorems.hex_1f.hex_b9.Thm_ThreeSum1960614_Machine_Light_powTable_ends

namespace Light
end Light
namespace ThreeSum
end ThreeSum
namespace ThreeSum.LightBlockCoefficients
end ThreeSum.LightBlockCoefficients
namespace ThreeSum1960614.Machine.Light
end ThreeSum1960614.Machine.Light
namespace ThreeSum1960614.Machine.ThreeSum
end ThreeSum1960614.Machine.ThreeSum
namespace ThreeSum1960614.Machine.ThreeSum.LightBlockCoefficients
end ThreeSum1960614.Machine.ThreeSum.LightBlockCoefficients

open _root_.ThreeSum
open _root_.ThreeSum1960614.Machine.ThreeSum

open _root_.ThreeSum.LightBlockCoefficients
open _root_.ThreeSum1960614.Machine.ThreeSum.LightBlockCoefficients

open _root_.Light
open _root_.ThreeSum1960614.Machine.Light
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {lim : _root_.ThreeSum1960614.Machine.Light.Limits} {P : _root_.ThreeSum1960614.Machine.Light.Program}

theorem ThreeSum1960614.Machine.ThreeSum.LightBlockCoefficients.meets {pMain pPowers pScale : ℕ}
    (hmain : P[pMain]? = some (_root_.ThreeSum1960614.Machine.ThreeSum.LightBlockCoefficients.body pPowers pScale))
    (hpowers : P[pPowers]? = some _root_.ThreeSum1960614.Machine.Light.powTableBody)
    (hscale : P[pScale]? = some _root_.ThreeSum1960614.Machine.ThreeSum.LightScaleArray.body)
    {μ : ℕ → ℤ} {J L p occ maps dst0 dst1 work U M d : ℕ}
    (sel : ℕ → ℕ) (w0 w1 : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 1 ≤ p)
    (hocc : occ+J ≤ dst0) (hmaps : maps+2*L*M ≤ dst0)
    (hdst0 : dst0+J*L ≤ dst1) (hdst1 : dst1+J*L ≤ work)
    (hspace : work+(J+1) ≤ lim.space)
    (hword : (_root_.ThreeSum.LightBlockCoefficients.word J p U : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsel : ∀ j < J, sel j < M)
    (hselRead : ∀ j < J, μ (occ+j) = (sel j : ℤ))
    (hread0 : ∀ s < M, ∀ i < L, μ (maps+2*L*s+i) = (w0 s i : ℤ))
    (hread1 : ∀ s < M, ∀ i < L, μ (maps+2*L*s+L+i) = (w1 s i : ℤ))
    (hbound0 : ∀ s < M, ∀ i < L, w0 s i ≤ U)
    (hbound1 : ∀ s < M, ∀ i < L, w1 s i ≤ U) :
    _root_.ThreeSum1960614.Machine.Light.Meets lim P pMain d [J,L,p,occ,maps,dst0,dst1,work] μ (_root_.ThreeSum.LightBlockCoefficients.time J L)
      (fun _ ν => _root_.ThreeSum.LightBlockCoefficients.Rows ν dst0 dst1 L p sel w0 w1 J ∧
        _root_.ThreeSum1960614.Machine.Light.Kept μ ν dst0 ∧ _root_.ThreeSum.LightBlockCoefficients.Powers ν work J p) := by sorry
