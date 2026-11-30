-- Prove2me | Theorems.hex_8d.hex_49.Thm_LateralTheory_E_CurveKrullDim_two_le_dim
-- name    : LateralTheory.E.CurveKrullDim.two_le_dim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:19:08.60179+00:00
-- url     : https://prove2.me/theorems/8d49f809-a351-4051-a960-997013896524
-- title:
--   Curve Krull Dim: two le dim
-- statement:
--   The Curve Krull Dim construction uses the two le dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveKrullDimTopology.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveKrullDimTopology.lean#L11-L24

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

theorem LateralTheory.E.CurveKrullDim.two_le_dim (A B : IrreducibleCloseds X) (hAB : (A : Set X) ⊂ B) (hB : (B : Set X) ≠ univ)
    [IrreducibleSpace X] : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X := by sorry
