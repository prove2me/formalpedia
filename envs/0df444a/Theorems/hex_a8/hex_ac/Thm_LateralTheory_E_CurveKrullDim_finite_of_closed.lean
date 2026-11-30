-- Prove2me | Theorems.hex_a8.hex_ac.Thm_LateralTheory_E_CurveKrullDim_finite_of_closed
-- name    : LateralTheory.E.CurveKrullDim.finite_of_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:52:54.961551+00:00
-- url     : https://prove2.me/theorems/a8ace493-d843-47d8-90c9-ed556ee20444
-- title:
--   Curve Krull Dim: finite of closed
-- statement:
--   The Curve Krull Dim construction uses the finite of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveKrullDimTopology.lean#L41-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveKrullDimTopology.lean#L41-L67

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

theorem LateralTheory.E.CurveKrullDim.finite_of_closed [IrreducibleSpace X] [T0Space X] [QuasiSober X] [NoetherianSpace X]
    (hd : topologicalKrullDim X ≤ 1) (Z : Set X) (hZ : IsClosed Z) (hne : Z ≠ univ) : Z.Finite := by sorry
