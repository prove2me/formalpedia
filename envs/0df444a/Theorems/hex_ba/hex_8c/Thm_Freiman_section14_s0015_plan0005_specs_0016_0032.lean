-- Prove2me | Theorems.hex_ba.hex_8c.Thm_Freiman_section14_s0015_plan0005_specs_0016_0032
-- name    : Freiman.section14_s0015_plan0005_specs_0016_0032
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T17:28:21.047621+00:00
-- url     : https://prove2.me/theorems/ba8cf838-4c88-4ffb-9131-4839a9fe111e
-- title:
--   Freiman.section14_s0015_plan0005_specs_0016_0032
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 15).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 16, section14SpecValid section14Catalog (section14State section14Catalog 15) ((section14State section14Catalog 15).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_plan0005_specs_0016_0032 : ∀ gs ∈ (((section14State section14Catalog 15).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 16, section14SpecValid section14Catalog (section14State section14Catalog 15) ((section14State section14Catalog 15).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
