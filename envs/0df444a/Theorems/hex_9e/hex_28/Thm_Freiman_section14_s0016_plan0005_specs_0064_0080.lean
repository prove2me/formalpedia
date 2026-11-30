-- Prove2me | Theorems.hex_9e.hex_28.Thm_Freiman_section14_s0016_plan0005_specs_0064_0080
-- name    : Freiman.section14_s0016_plan0005_specs_0064_0080
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T22:18:44.832806+00:00
-- url     : https://prove2.me/theorems/9e280d26-2cb9-45ff-938d-9fafc4fd108d
-- title:
--   Freiman.section14_s0016_plan0005_specs_0064_0080
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 16).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 16, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_plan0005_specs_0064_0080 : ∀ gs ∈ (((section14State section14Catalog 16).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 16, section14SpecValid section14Catalog (section14State section14Catalog 16) ((section14State section14Catalog 16).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
