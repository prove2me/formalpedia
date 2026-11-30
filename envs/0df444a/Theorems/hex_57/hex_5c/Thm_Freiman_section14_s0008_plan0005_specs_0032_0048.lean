-- Prove2me | Theorems.hex_57.hex_5c.Thm_Freiman_section14_s0008_plan0005_specs_0032_0048
-- name    : Freiman.section14_s0008_plan0005_specs_0032_0048
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T06:27:27.358488+00:00
-- url     : https://prove2.me/theorems/575c7dc9-5684-4658-88b4-70cb9abf549d
-- title:
--   Freiman.section14_s0008_plan0005_specs_0032_0048
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 8).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 16, section14SpecValid section14Catalog (section14State section14Catalog 8) ((section14State section14Catalog 8).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_plan0005_specs_0032_0048 : ∀ gs ∈ (((section14State section14Catalog 8).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 32).take 16, section14SpecValid section14Catalog (section14State section14Catalog 8) ((section14State section14Catalog 8).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
