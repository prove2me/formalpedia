-- Prove2me | Theorems.hex_53.hex_25.Thm_FD1D_V5_Transport_stateDyadicMassAt_leaf_probability
-- name    : FD1D.V5.Transport.stateDyadicMassAt_leaf_probability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:05:20.112649+00:00
-- url     : https://prove2.me/theorems/5325fbed-7ecd-5893-aab2-bbb808ca9df6
-- title:
--   Transport: state Dyadic Mass At leaf probability
-- statement:
--   The Transport construction uses the state Dyadic Mass At leaf probability property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L85-L91
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L85-L91

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_27.hex_01.Thm_FD1D_HierarchicalDynamics_stateDyadicMassAt_leaf_probability
attribute [local simp] FD1D.HierarchicalDynamics.stateDyadicMassAt_leaf_probability


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.stateDyadicMassAt_leaf_probability
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    stateDyadicMassAt a x L 0 w =
      .leaf ((Dynamics.deletionRule a ha hm).prob x w) := by sorry
