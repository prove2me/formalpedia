-- Prove2me | Theorems.hex_51.hex_6c.Thm_Freiman_section14_s0010_plan0003_specs_0000_0016
-- name    : Freiman.section14_s0010_plan0003_specs_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T15:56:07.068506+00:00
-- url     : https://prove2.me/theorems/516c55f9-28de-4ac0-8597-c530f7cf4f3b
-- title:
--   Freiman.section14_s0010_plan0003_specs_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 10).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_plan0003_specs_0000_0016 : ∀ gs ∈ (((section14State section14Catalog 10).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
