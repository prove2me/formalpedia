-- Prove2me | Theorems.hex_ac.hex_ff.Thm_CountingMatroid_Analysis_ChainStepIntervalReplay_foldl_successReplay
-- name    : CountingMatroid.Analysis.ChainStepIntervalReplay.foldl_successReplay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-24T15:37:09.237824+00:00
-- url     : https://prove2.me/theorems/acffdc0d-fedb-448f-b058-7a0e01499136
-- title:
--   Successful interval replay is preserved by absorbing folds
-- statement:
--   Let $\alpha,\beta$ be types and let $f$ be a tape-dependent update that takes an optional state in $\beta$ and an input in $\alpha$, returning a charged computation with an optional state. Let $c:\beta\to\mathbb N$ record the state's tape cursor. Assume that failure is absorbing, so an update of $\operatorname{none}$ always returns $\operatorname{none}$. Assume also that every update from a state $b$ has successful interval replay: if its value on tape $\omega$ is $b'$, then $c(b)\le c(b')$, and agreement of tapes on $[c(b),c(b'))$ forces the same returned value.
--
--   For any finite input list $\ell$, initial state $b$, tape $\omega$, and successful final state $d$ of the left fold $F_\ell$, one has
--
--   $$c(b)\le c(d),\qquad \omega'|_{[c(b),c(d))}=\omega|_{[c(b),c(d))}\ \Longrightarrow\ F_\ell(\omega',b)=\operatorname{some}(d).$$
--
--   The fold uses the same tape throughout. This compositional lemma transfers local tape locality to complete successful iterations.
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/ChainStepIntervalReplay.lean#L43-L75

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_00.hex_ef.Def_CountingMatroid_Analysis_BoundedUniformReplay
import Definitions.hex_17.hex_cf.Def_CountingMatroid_Analysis_ChainStepIntervalReplay
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF

namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
set_option autoImplicit false

/-!
Success-path replay for the charged chain step. A successful transition has
a monotone cursor and depends only on its consumed bit interval. The generic
option-fold lemma also retains the program's absorbing abort state.
-/

namespace CountingMatroid.Analysis.ChainStepIntervalReplay
end CountingMatroid.Analysis.ChainStepIntervalReplay
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.ChainStepIntervalReplay
open CountingMatroid.Model CountingMatroid.Model.Operations CountingMatroid.Program
open CountingMatroid.Analysis.BoundedUniformReplay

theorem CountingMatroid.Analysis.ChainStepIntervalReplay.foldl_successReplay {α β : Type}
    (f : (ℕ → Bool) → Option β → α → Arlib.Computation.Charged Op Cell (Option β))
    (cursor : β → ℕ)
    (hnone : ∀ tape a, (f tape none a).val = none)
    (hstep : ∀ b a, SuccessReplay (fun tape => (f tape (some b) a).val)
      cursor (cursor b)) (xs : List α) (b : β) :
    SuccessReplay (fun tape =>
      (Arlib.Computation.Charged.foldl (f tape) xs (some b)).val) cursor (cursor b) := by sorry
