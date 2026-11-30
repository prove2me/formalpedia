-- Prove2me | Theorems.hex_59.hex_36.Thm_Freiman_section14_s0016_plan0007_specs_0032_0048
-- name    : Freiman.section14_s0016_plan0007_specs_0032_0048
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T22:28:07.864393+00:00
-- url     : https://prove2.me/theorems/593624eb-28ff-4244-aff0-3bac30947341
-- title:
--   Freiman.section14_s0016_plan0007_specs_0032_0048
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 16).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 16, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_plan0007_specs_0032_0048 : ∀ gs ∈ (((section14State section14Catalog 16).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 16, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
