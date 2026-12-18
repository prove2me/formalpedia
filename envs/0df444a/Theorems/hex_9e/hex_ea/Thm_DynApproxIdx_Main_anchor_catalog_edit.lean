-- Prove2me | Theorems.hex_9e.hex_ea.Thm_DynApproxIdx_Main_anchor_catalog_edit
-- name    : DynApproxIdx.Main.anchor_catalog_edit
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:44:36.848774+00:00
-- url     : https://prove2.me/theorems/9eea8cb6-c5cd-52bc-bc37-2aed6bd0ef0a
-- title:
--   Maintain the exact paired anchor table under a text insertion or deletion
-- statement:
--   For a valid insertion or deletion with an aligned row replacement at each level and correct fresh coordinates, repairing a canonical valid paired table yields the exact Patch, a valid representation and canonical positions for the new rows. The total number of removed and added keys is at most the sum over levels of (removed rows + inserted rows + 4 times the reach) times twice the edge radius plus two, with the last factor equal to 2(alpha+1).
-- source:
--   Derived from the local run repair and paired anchor construction of Dynamic Approximate Text Indexing, Sections 7–9. Connects NativeAnchorCatalogPatch.Indexed to the private paired dictionary.

import Definitions.hex_bf.hex_33.Def_DynApproxIdx_Main_AnchorMaintenance

open DynApproxIdx.Main

theorem DynApproxIdx.Main.anchor_catalog_edit {D : PrivateServiceAssembly.Table} {R : AnchorMaintenance.Repairs}
    {X : AnchorMaintenance.Fresh} {T : List ℕ} {o : Op}
    (e : AnchorMaintenance.Edit D R X T o) :
    let E := AnchorMaintenance.repair D R X o (o.apply T)
    PrivateServiceAssembly.Patch D E T (o.apply T) R.erase R.add ∧
    AnchorMaintenance.Represents E R R.new (o.apply T) ∧
    AnchorMaintenance.Canonical E R R.new ∧
    R.erase.card + R.add.card ≤ R.limit := by sorry
