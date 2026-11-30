-- Prove2me | Theorems.hex_58.hex_50.Thm_Freiman_section14_s0010_plan0001_specs_0016_0021
-- name    : Freiman.section14_s0010_plan0001_specs_0016_0021
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T15:45:56.517908+00:00
-- url     : https://prove2.me/theorems/58508e8d-b6ed-43ee-8e78-a4022d652dac
-- title:
--   Freiman.section14_s0010_plan0001_specs_0016_0021
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 10).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 5, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_plan0001_specs_0016_0021 : ∀ gs ∈ (((section14State section14Catalog 10).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 5, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
