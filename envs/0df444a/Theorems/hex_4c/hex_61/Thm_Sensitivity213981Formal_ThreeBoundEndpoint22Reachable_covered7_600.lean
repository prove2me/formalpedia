-- Prove2me | Theorems.hex_4c.hex_61.Thm_Sensitivity213981Formal_ThreeBoundEndpoint22Reachable_covered7_600
-- name    : Sensitivity213981Formal.ThreeBoundEndpoint22Reachable.covered7_600
-- status  : Proved
-- author  : @yousofy
-- created : 2026-10-27T04:17:23.677079+00:00
-- url     : https://prove2.me/theorems/4c61011d-826f-4b47-ba5b-a88284953f06
-- title:
--   covered7 600 — Boolean sensitivity certificate
-- statement:
--   The following universally quantified assertion holds for the finite sets, Boolean families, tournament data, and profile coordinates defined in the imported interfaces. Each binder specifies the domain of its variable, and bracketed conditions specify finite or ordered structures.
--
--   $$
--   \operatorname{RelaxedReachable.Covers}\bigl(\operatorname{Endpoint22Packed.tree}, \operatorname{List.take}\bigl(40, \operatorname{List.drop}\bigl(600, \operatorname{Endpoint22Types.types7}\bigr)\bigr)\bigr)
--   $$
--
--   Here $\mathbb B=\{\mathsf{false},\mathsf{true}\}$; $\mathcal P_{\mathrm{fin}}(X)$ denotes the finite subsets of $X$. Named functions and predicates refer to their definitions in the cited source. This result supplies the corresponding covered7 600 step in the verified $22$-level sensitivity construction.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; Endpoint22ReachTypes7.lean, lines 695–737.

import Definitions.hex_a9.hex_3c.Def_Sensitivity213981Formal_Endpoint22ReachChecks155
import Definitions.hex_36.hex_49.Def_Sensitivity213981Formal_Endpoint22ReachChecks156
import Definitions.hex_43.hex_f6.Def_Sensitivity213981Formal_Endpoint22ReachChecks157
import Definitions.hex_3f.hex_ee.Def_Sensitivity213981Formal_Endpoint22ReachChecks158
import Definitions.hex_20.hex_fc.Def_Sensitivity213981Formal_Endpoint22ReachChecks159
import Definitions.hex_8b.hex_00.Def_Sensitivity213981Formal_Endpoint22ReachChecks160
import Definitions.hex_6b.hex_ea.Def_Sensitivity213981Formal_Endpoint22ReachChecks161
import Definitions.hex_51.hex_d3.Def_Sensitivity213981Formal_Endpoint22ReachChecks162
import Definitions.hex_39.hex_bb.Def_Sensitivity213981Formal_Endpoint22ReachChecks163
import Definitions.hex_58.hex_fc.Def_Sensitivity213981Formal_Endpoint22ReachChecks164
import Definitions.hex_e7.hex_8b.Def_Sensitivity213981Formal_Endpoint22ReachChecks165
import Definitions.hex_a6.hex_cd.Def_Sensitivity213981Formal_Endpoint22ReachChecks166
import Definitions.hex_e3.hex_5f.Def_Sensitivity213981Formal_Endpoint22ReachChecks167
import Definitions.hex_88.hex_a2.Def_Sensitivity213981Formal_Endpoint22ReachChecks168
import Definitions.hex_84.hex_6e.Def_Sensitivity213981Formal_Endpoint22ReachChecks169
import Definitions.hex_44.hex_74.Def_Sensitivity213981Formal_Endpoint22ReachChecks170
import Definitions.hex_70.hex_0b.Def_Sensitivity213981Formal_Endpoint22ReachChecks171
import Definitions.hex_9d.hex_41.Def_Sensitivity213981Formal_Endpoint22ReachChecks172
import Definitions.hex_25.hex_f7.Def_Sensitivity213981Formal_Endpoint22ReachChecks173
import Definitions.hex_18.hex_30.Def_Sensitivity213981Formal_Endpoint22ReachChecks174
import Definitions.hex_23.hex_2d.Def_Sensitivity213981Formal_Endpoint22ReachChecks175
import Definitions.hex_0f.hex_9e.Def_Sensitivity213981Formal_Endpoint22ReachChecks176
import Definitions.hex_d6.hex_94.Def_Sensitivity213981Formal_Endpoint22ReachChecks177
import Definitions.hex_fa.hex_8c.Def_Sensitivity213981Formal_Endpoint22ReachChecks178
import Definitions.hex_ca.hex_1a.Def_Sensitivity213981Formal_Endpoint22ReachChecks179
import Definitions.hex_7d.hex_d0.Def_Sensitivity213981Formal_Endpoint22ReachChecks180
import Definitions.hex_7b.hex_82.Def_Sensitivity213981Formal_Endpoint22ReachChecks181
import Definitions.hex_0e.hex_dc.Def_Sensitivity213981Formal_Endpoint22ReachChecks182
import Definitions.hex_61.hex_34.Def_Sensitivity213981Formal_Endpoint22ReachChecks183
import Definitions.hex_2f.hex_8c.Def_Sensitivity213981Formal_Endpoint22ReachChecks184
import Definitions.hex_37.hex_fc.Def_Sensitivity213981Formal_Endpoint22ReachChecks185
import Definitions.hex_d0.hex_a2.Def_Sensitivity213981Formal_Endpoint22ReachChecks186
import Definitions.hex_6e.hex_57.Def_Sensitivity213981Formal_Endpoint22ReachChecks187
import Definitions.hex_bd.hex_f8.Def_Sensitivity213981Formal_Endpoint22ReachChecks188
import Definitions.hex_47.hex_3b.Def_Sensitivity213981Formal_Endpoint22ReachChecks189
import Definitions.hex_c1.hex_76.Def_Sensitivity213981Formal_Endpoint22ReachChecks190
import Definitions.hex_48.hex_08.Def_Sensitivity213981Formal_Endpoint22ReachChecks191
import Definitions.hex_46.hex_b5.Def_Sensitivity213981Formal_Endpoint22ReachChecks192
import Definitions.hex_0b.hex_ac.Def_Sensitivity213981Formal_Endpoint22ReachChecks193
import Definitions.hex_6a.hex_0e.Def_Sensitivity213981Formal_Endpoint22TypeData
import Definitions.hex_d3.hex_58.Def_Sensitivity213981Formal_Endpoint22TypeSplit
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_65.hex_73.Def_Sensitivity213981Formal_RelaxedReachableSearch
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem Sensitivity213981Formal.ThreeBoundEndpoint22Reachable.covered7_600 :
Sensitivity213981Formal.ThreeBoundRelaxedReachable.Covers Sensitivity213981Formal.ThreeBoundEndpoint22Packed.tree
  (@List.take.{0} (List.{0} Sensitivity213981Formal.ThreeBoundQ3.Kind)
    (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))
    (@List.drop.{0} (List.{0} Sensitivity213981Formal.ThreeBoundQ3.Kind)
      (@OfNat.ofNat.{0} Nat (nat_lit 600) (instOfNatNat (nat_lit 600)))
      Sensitivity213981Formal.ThreeBoundEndpoint22Types.types7)) := by sorry
