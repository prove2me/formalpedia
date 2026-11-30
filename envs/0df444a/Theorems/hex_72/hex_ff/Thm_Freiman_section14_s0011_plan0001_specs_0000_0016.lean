-- Prove2me | Theorems.hex_72.hex_ff.Thm_Freiman_section14_s0011_plan0001_specs_0000_0016
-- name    : Freiman.section14_s0011_plan0001_specs_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T11:32:43.756505+00:00
-- url     : https://prove2.me/theorems/72ff0071-3e62-453e-8b8f-5b6758abd456
-- title:
--   Freiman.section14_s0011_plan0001_specs_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 11).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_plan0001_specs_0000_0016 : ∀ gs ∈ (((section14State section14Catalog 11).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
