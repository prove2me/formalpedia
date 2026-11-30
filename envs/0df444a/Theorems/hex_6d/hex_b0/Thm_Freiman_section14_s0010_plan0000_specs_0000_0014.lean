-- Prove2me | Theorems.hex_6d.hex_b0.Thm_Freiman_section14_s0010_plan0000_specs_0000_0014
-- name    : Freiman.section14_s0010_plan0000_specs_0000_0014
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T15:40:48.555961+00:00
-- url     : https://prove2.me/theorems/6db0395d-7f6d-48c3-a65d-191d1f1c818c
-- title:
--   Freiman.section14_s0010_plan0000_specs_0000_0014
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 10).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 14, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_plan0000_specs_0000_0014 : ∀ gs ∈ (((section14State section14Catalog 10).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 14, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
