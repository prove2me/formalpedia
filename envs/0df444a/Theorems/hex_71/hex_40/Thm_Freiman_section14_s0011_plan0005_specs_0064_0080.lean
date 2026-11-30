-- Prove2me | Theorems.hex_71.hex_40.Thm_Freiman_section14_s0011_plan0005_specs_0064_0080
-- name    : Freiman.section14_s0011_plan0005_specs_0064_0080
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T12:02:52.892268+00:00
-- url     : https://prove2.me/theorems/714082fb-f8e3-45cb-9fba-39bfbd81d2ce
-- title:
--   Freiman.section14_s0011_plan0005_specs_0064_0080
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 11).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_plan0005_specs_0064_0080 : ∀ gs ∈ (((section14State section14Catalog 11).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
