-- Prove2me | Theorems.hex_ab.hex_71.Thm_LateralTheory_E_CurveKrullDim_closed_of_ne_univ
-- name    : LateralTheory.E.CurveKrullDim.closed_of_ne_univ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:19:01.644211+00:00
-- url     : https://prove2.me/theorems/ab716243-86b3-4eaf-aa73-d77120408f43
-- title:
--   Curve Krull Dim: closed of ne univ
-- statement:
--   The Curve Krull Dim construction uses the closed of ne univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveKrullDimTopology.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveKrullDimTopology.lean#L26-L39

import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bb.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_CurveKrullDimTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Topology TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.CurveKrullDim
variable {X : Type} [TopologicalSpace X]

theorem LateralTheory.E.CurveKrullDim.closed_of_ne_univ [IrreducibleSpace X] [T0Space X] (hd : topologicalKrullDim X ≤ 1) (z : X)
    (hz : closure ({z} : Set X) ≠ univ) : IsClosed ({z} : Set X) := by sorry
