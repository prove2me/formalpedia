-- Prove2me | Theorems.hex_55.hex_de.Thm_ThreeSum1960614_Machine_ThreeSum_LightQueryBox_meets
-- name    : ThreeSum1960614.Machine.ThreeSum.LightQueryBox.meets
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-10-15T07:14:21.224796+00:00
-- url     : https://prove2.me/theorems/55de577a-8161-421b-8db3-b5858c9d1505
-- title:
--   Execution of a canonical sparse-query box
-- statement:
--   Let $Q,U\subseteq\operatorname{Fin}(L)$ with $U\subseteq Q$, cutoff $c\le L$ and $|Q\setminus U|\le c$, and integer subset weight function $f$ be given. Suppose memory stores every exact compact box stage of $f$ through width $L$ at base $b$, ending before scratch $w$. Let $\lambda,P,d$ be limits, program and depth, with the box, least-coordinate, stage-lookup, capacity, address, subset-setup and erasure bodies identified by their literal records. Assume addresses fit words, Pascal/power scratch fits memory, $(L+1)2^{L+1}$ fits a word and $d+L+6$ is allowed. The procedure computes the canonical box itself and returns
--
--   $$\operatorname{boxSum}(Q\setminus U,\operatorname{queryFree}(Q,U),f)$$
--
--   within its stated time, preserving all cells below $w$.
--
--   This turns canonical sparse boxes into exact reads from constructed transform stages, with no supplied minimum or address advice.
-- source:
--   https://github.com/Anchen0823/three-sum-1960614/blob/8c25c0325de5be4286413f39ca0c9278aad33f52/Submission/ThreeSum/LightQueryBox.lean#L33-L126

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
import Definitions.hex_1c.hex_55.Def_ThreeSum1960614_Machine_Bundle014
import Definitions.hex_8c.hex_86.Def_ThreeSum1960614_Machine_Bundle015
import Definitions.hex_b2.hex_92.Def_ThreeSum1960614_Machine_Bundle017
import Definitions.hex_12.hex_04.Def_ThreeSum1960614_Machine_Bundle018
import Definitions.hex_e6.hex_f9.Def_ThreeSum1960614_Machine_Bundle019
import Definitions.hex_1c.hex_fe.Def_ThreeSum1960614_Machine_Bundle020
import Definitions.hex_8d.hex_fe.Def_ThreeSum1960614_Machine_Bundle021
import Definitions.hex_d9.hex_a2.Def_ThreeSum1962Source_Bundle01
import Definitions.hex_ed.hex_6c.Def_ThreeSum1962Source_Bundle02
import Definitions.hex_53.hex_44.Def_ThreeSum1962Source_Bundle03
import Definitions.hex_e4.hex_ca.Def_ThreeSum1962Source_Bundle04
import Definitions.hex_b5.hex_df.Def_ThreeSum1962Source_Bundle05
import Definitions.hex_6d.hex_5e.Def_ThreeSum1962Source_Bundle06
import Definitions.hex_17.hex_ac.Def_ThreeSum1962Source_Bundle07
import Definitions.hex_a4.hex_fb.Def_ThreeSum1962Source_Bundle08
import Definitions.hex_f0.hex_32.Def_ThreeSum1962Source_Bundle09
import Definitions.hex_2d.hex_62.Def_ThreeSum1962Source_Bundle10
import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Notation
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.SuccPred
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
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
import Theorems.hex_ea.hex_c5.Thm_ThreeSum1960614_Machine_ThreeSum_LightMaskMinimum_meets
import Theorems.hex_99.hex_4d.Thm_ThreeSum1960614_Machine_ThreeSum_LightStageLookup_meets
import Theorems.hex_dd.hex_e1.Thm_ThreeSum_BoxStages_partialZeta_eq_boxSum
import Theorems.hex_58.hex_9f.Thm_ThreeSum_MaskDifference_subsetMask_union_sdiff
import Theorems.hex_e5.hex_0e.Thm_ThreeSum_SubsetAddress_layerRank_lt

namespace Light
end Light
namespace ThreeSum
end ThreeSum
namespace ThreeSum.LightPascal
end ThreeSum.LightPascal
namespace ThreeSum.LightQueryBox
end ThreeSum.LightQueryBox
namespace ThreeSum.LightSubsetAddress
end ThreeSum.LightSubsetAddress
namespace ThreeSum.MaskDifference
end ThreeSum.MaskDifference
namespace ThreeSum.SubsetAddress
end ThreeSum.SubsetAddress
namespace ThreeSum1960614.Machine.Light
end ThreeSum1960614.Machine.Light
namespace ThreeSum1960614.Machine.ThreeSum
end ThreeSum1960614.Machine.ThreeSum
namespace ThreeSum1960614.Machine.ThreeSum.LightPascal
end ThreeSum1960614.Machine.ThreeSum.LightPascal
namespace ThreeSum1960614.Machine.ThreeSum.LightQueryBox
end ThreeSum1960614.Machine.ThreeSum.LightQueryBox
namespace ThreeSum1960614.Machine.ThreeSum.LightSubsetAddress
end ThreeSum1960614.Machine.ThreeSum.LightSubsetAddress
namespace ThreeSum1960614.Machine.ThreeSum.MaskDifference
end ThreeSum1960614.Machine.ThreeSum.MaskDifference
namespace ThreeSum1960614.Machine.ThreeSum.SubsetAddress
end ThreeSum1960614.Machine.ThreeSum.SubsetAddress

open _root_.ThreeSum
open _root_.ThreeSum1960614.Machine.ThreeSum

open _root_.ThreeSum.LightQueryBox
open _root_.ThreeSum1960614.Machine.ThreeSum.LightQueryBox

open _root_.Light
open _root_.ThreeSum1960614.Machine.Light
open _root_.ThreeSum.SubsetAddress
open _root_.ThreeSum1960614.Machine.ThreeSum.SubsetAddress
open _root_.ThreeSum.MaskDifference
open _root_.ThreeSum1960614.Machine.ThreeSum.MaskDifference
open _root_.ThreeSum.LightPascal
open _root_.ThreeSum1960614.Machine.ThreeSum.LightPascal
open _root_.ThreeSum.LightSubsetAddress
open _root_.ThreeSum1960614.Machine.ThreeSum.LightSubsetAddress
variable {lim : _root_.ThreeSum1960614.Machine.Light.Limits} {P : _root_.ThreeSum1960614.Machine.Light.Program}

theorem ThreeSum1960614.Machine.ThreeSum.LightQueryBox.meets
    {pMain pMinimum pLookup pSize pAddress pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hmain : P[pMain]? = some (_root_.ThreeSum1960614.Machine.ThreeSum.LightQueryBox.body pMinimum pLookup))
    (hMinimum : P[pMinimum]? = some (_root_.ThreeSum1960614.Machine.ThreeSum.LightMaskMinimum.body pPowers pErase))
    (hLookup : P[pLookup]? = some (_root_.ThreeSum1960614.Machine.ThreeSum.LightStageLookup.body pSize pAddress))
    (hSize : P[pSize]? = some (_root_.ThreeSum1960614.Machine.ThreeSum.LightDownsetSize.body pSetup pOffset))
    (hAddress : P[pAddress]? = some (_root_.ThreeSum1960614.Machine.ThreeSum.LightDownsetAddress.body pSetup pOffset))
    (C : _root_.ThreeSum1960614.Machine.ThreeSum.LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some _root_.ThreeSum1960614.Machine.ThreeSum.LightSubsetOffset.body)
    (hErase : P[pErase]? = some (_root_.ThreeSum1960614.Machine.ThreeSum.LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L cut base work d : ℕ}
    (Q U : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*_root_.ThreeSum.SubsetAddress.downsetCap L cut ≤ work)
    (hspace : work+_root_.ThreeSum.LightPascal.tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hU : U ⊆ Q) (hflags : (Q \ U).card ≤ cut)
    (hstored : _root_.ThreeSum.LightBoxStages.StoredThrough μ base cut weight L)
    (hd : d+L+6 ≤ lim.depth) :
    _root_.ThreeSum1960614.Machine.Light.Meets lim P pMain d [L,cut,Q.card,_root_.ThreeSum.SubsetAddress.subsetMask Q,U.card,_root_.ThreeSum.SubsetAddress.subsetMask U,base,work] μ (_root_.ThreeSum.LightQueryBox.time L)
      (fun r μ' => r = _root_.ThreeSum.SparseBoxes.boxSum (Q \ U) (_root_.ThreeSum.SparseBoxes.queryFree Q U) weight ∧
        _root_.ThreeSum1960614.Machine.Light.Kept μ μ' work) := by sorry
