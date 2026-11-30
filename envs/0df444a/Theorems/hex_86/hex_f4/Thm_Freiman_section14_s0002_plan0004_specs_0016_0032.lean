-- Prove2me | Theorems.hex_86.hex_f4.Thm_Freiman_section14_s0002_plan0004_specs_0016_0032
-- name    : Freiman.section14_s0002_plan0004_specs_0016_0032
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T04:22:14.382852+00:00
-- url     : https://prove2.me/theorems/86f47cb5-f8e5-496c-99fb-aa73da713c88
-- title:
--   Freiman.section14_s0002_plan0004_specs_0016_0032
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 2).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 16, section14SpecValid section14Catalog (section14State section14Catalog 2) ((section14State section14Catalog 2).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_plan0004_specs_0016_0032 : ∀ gs ∈ (((section14State section14Catalog 2).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 16, section14SpecValid section14Catalog (section14State section14Catalog 2) ((section14State section14Catalog 2).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
