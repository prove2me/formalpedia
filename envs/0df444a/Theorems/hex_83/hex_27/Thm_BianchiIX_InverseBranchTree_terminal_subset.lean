-- Prove2me | Theorems.hex_83.hex_27.Thm_BianchiIX_InverseBranchTree_terminal_subset
-- name    : BianchiIX.InverseBranchTree.terminal_subset
-- status  : Proved
-- author  : @trppppp
-- created : 2026-11-04T17:44:35.66641+00:00
-- url     : https://prove2.me/theorems/8327d974-0943-4622-bf23-021fc4617e91
-- title:
--   Terminal domains stay in a common set
-- statement:
--   Let $T$ be an inverse-branch tree with open root
--   $R\subset\mathbb R$. For every finite positive-digit word $v$ and digit $a$,
--   let $U_{v,a}\subset\mathbb R$ be open and let $h_{v,a}:\mathbb R\to\mathbb R$
--   be continuous and injective on $U_{v,a}$. For fixed $v$, assume the images
--   $h_{v,a}(U_{v,a})$ are pairwise disjoint. Define
--   $$K_\varnothing=R,\qquad K_{va}=U_{v,a}\cap h_{v,a}^{-1}(K_v),$$
--   $$H_\varnothing=\mathrm{id},\qquad H_{va}=H_v\circ h_{v,a},\qquad C_v=H_v(K_v),$$
--   $$D_v=K_v\setminus\bigcup_a h_{v,a}(U_{v,a}),\qquad S_n=\bigcup_{|v|=n}C_v.$$
--   Here $va$ denotes appending the digit $a$ to $v$.
--   If $R\subset A$ and $U_{v,a}\subset A$ for
--   all $v,a$, then $K_v\subset A$ for every word $v$.
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Statistics/TreeMeasure.lean#L24-L30

import Definitions.hex_80.hex_f4.Def_BianchiIX_Statistics_BranchTree
import Definitions.hex_c1.hex_16.Def_BianchiIX_Statistics_TreeMeasure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.OrderIsoNat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Set MeasureTheory
open scoped NNReal ENNReal
open BianchiIX
open BianchiIX.InverseBranchTree
variable (T : InverseBranchTree)

theorem BianchiIX.InverseBranchTree.terminal_subset {S : Set ℝ} (hroot : T.root ⊆ S)
    (hdom : ∀ w a, T.domain w a ⊆ S) (w : List ℕ+) : T.terminal w ⊆ S := by sorry
