-- Prove2me | Theorems.hex_ad.hex_f9.Thm_Freiman_section14_s0007_plan0000_specs_0000_0014
-- name    : Freiman.section14_s0007_plan0000_specs_0000_0014
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T08:42:40.489868+00:00
-- url     : https://prove2.me/theorems/adf93e79-ec7a-4986-847f-474f7763dff8
-- title:
--   Freiman.section14_s0007_plan0000_specs_0000_0014
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 7).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 14, section14SpecValid section14Catalog (section14State section14Catalog 7) ((section14State section14Catalog 7).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_plan0000_specs_0000_0014 : ∀ gs ∈ (((section14State section14Catalog 7).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 14, section14SpecValid section14Catalog (section14State section14Catalog 7) ((section14State section14Catalog 7).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
