-- Prove2me | Theorems.hex_a5.hex_8a.Thm_Freiman_section14_s0011_plan0001_specs_0016_0021
-- name    : Freiman.section14_s0011_plan0001_specs_0016_0021
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T11:33:05.618262+00:00
-- url     : https://prove2.me/theorems/a58ab501-ff3b-4227-8a70-14a28791f7ea
-- title:
--   Freiman.section14_s0011_plan0001_specs_0016_0021
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 11).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 5, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_plan0001_specs_0016_0021 : ∀ gs ∈ (((section14State section14Catalog 11).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 5, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
