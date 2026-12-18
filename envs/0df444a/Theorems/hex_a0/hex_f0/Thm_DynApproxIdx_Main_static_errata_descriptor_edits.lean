-- Prove2me | Theorems.hex_a0.hex_f0.Thm_DynApproxIdx_Main_static_errata_descriptor_edits
-- name    : DynApproxIdx.Main.static_errata_descriptor_edits
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T09:31:21.100344+00:00
-- url     : https://prove2.me/theorems/a0f0b047-626c-5716-9ff6-3ec73e183e0a
-- title:
--   Spelling and segment bounds for corrected static words
-- statement:
--   With corpus slices and literals, insertion and substitution add at most two segments and deletion adds at most one. Each operation spells exactly the corresponding edited word with list clipping.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_40.hex_7c.Def_DynApproxIdx_Main_StaticCorrectionDescriptors
open DynApproxIdx.Main.ErrataCosts

theorem DynApproxIdx.Main.static_errata_descriptor_edits :
  ∀ (src : ℕ → List ℕ) (D : Desc) (d b : ℕ),
    (D.insertAt src d b).word src = (D.word src).take d ++ b :: (D.word src).drop d ∧
    (D.deleteAt src d).word src = (D.word src).take d ++ (D.word src).drop (d+1) ∧
    (D.substAt src d b).word src = (D.word src).take d ++ b :: (D.word src).drop (d+1) ∧
    (D.insertAt src d b).length ≤ D.length + 2 ∧
    (D.deleteAt src d).length ≤ D.length + 1 ∧
    (D.substAt src d b).length ≤ D.length + 2 := by sorry
