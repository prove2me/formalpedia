-- Prove2me | Theorems.hex_86.hex_b2.Thm_FD1D_SupplyConfiguration_selectedSupplyPoint_sub_quantile_le_ae
-- name    : FD1D.SupplyConfiguration.selectedSupplyPoint_sub_quantile_le_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:24:49.492166+00:00
-- url     : https://prove2.me/theorems/86b22890-ce80-54b2-9ca8-c55c2ed67f5a
-- title:
--   Supply Configuration: selected Supply Point sub quantile le ae
-- statement:
--   The one-cell coupling bound holds almost everywhere under uniform demand.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Spatial.lean#L573-L588
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Spatial.lean#L573-L588

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Set MeasureTheory
open FD1D.SupplyConfiguration
variable {L m : ℕ}

theorem FD1D.SupplyConfiguration.selectedSupplyPoint_sub_quantile_le_ae
    (C : SupplyConfiguration L m) (q : DyadicMass L)
    (hq : q.IsProbability) (hsupport : C.Supports q)
    (fallback : Fin m) :
    ∀ᵐ u ∂DyadicMass.uniformDemand,
      |C.selectedSupplyPoint q fallback u - q.quantile u| ≤
        dyadicCellWidth L := by sorry
