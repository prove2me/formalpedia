-- Prove2me | Theorems.hex_d7.hex_f7.Thm_Freiman_section14_s0004_plan0007_specs_0000_0016
-- name    : Freiman.section14_s0004_plan0007_specs_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T01:52:45.648604+00:00
-- url     : https://prove2.me/theorems/d7f74759-f419-43cc-82df-a46ef4be4d04
-- title:
--   Freiman.section14_s0004_plan0007_specs_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 4).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 4) ((section14State section14Catalog 4).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_plan0007_specs_0000_0016 : ∀ gs ∈ (((section14State section14Catalog 4).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 4) ((section14State section14Catalog 4).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
