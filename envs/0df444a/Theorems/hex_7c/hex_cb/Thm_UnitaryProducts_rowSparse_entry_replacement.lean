-- Prove2me | Theorems.hex_7c.hex_cb.Thm_UnitaryProducts_rowSparse_entry_replacement
-- name    : UnitaryProducts.rowSparse_entry_replacement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:53.693987+00:00
-- url     : https://prove2.me/theorems/7ccbe6ad-3fea-518c-b64c-6ad78356c269
-- title:
--   Unitary Products: row Sparse entry replacement
-- statement:
--   A zero-preserving entry replacement preserves row sparsity, as does its error (§3.1: "Since an
--   odd $F$ has $F(0)=0$ and so keeps zero entries zero, the count is at most the number of nonzero
--   entries").
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/EntryError.lean#L33-L39
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/EntryError.lean#L33-L39

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence
public import Definitions.hex_4a.hex_84.Def_UnitaryProducts_Approximation_EntryError
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.rowSparse_entry_replacement {A B : 𝕄} {s : ℕ}
    (hs : RowSparse s A) (hz : ∀ i j, A i j = 0 → B i j = 0) :
    RowSparse s B ∧ RowSparse s (A - B) := by sorry
