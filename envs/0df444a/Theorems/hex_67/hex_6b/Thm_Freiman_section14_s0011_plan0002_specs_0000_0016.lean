-- Prove2me | Theorems.hex_67.hex_6b.Thm_Freiman_section14_s0011_plan0002_specs_0000_0016
-- name    : Freiman.section14_s0011_plan0002_specs_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T11:33:51.525705+00:00
-- url     : https://prove2.me/theorems/676bf626-7548-4193-b239-8bf068f84ef8
-- title:
--   Freiman.section14_s0011_plan0002_specs_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 11).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_plan0002_specs_0000_0016 : ∀ gs ∈ (((section14State section14Catalog 11).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
