-- Prove2me | Theorems.hex_82.hex_bb.Thm_Freiman_section14_s0004_plan0001_specs_0000_0016
-- name    : Freiman.section14_s0004_plan0001_specs_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T01:28:20.69632+00:00
-- url     : https://prove2.me/theorems/82bba8c5-6dda-40ed-8247-07953ba099c8
-- title:
--   Freiman.section14_s0004_plan0001_specs_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 4).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 4) ((section14State section14Catalog 4).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_plan0001_specs_0000_0016 : ∀ gs ∈ (((section14State section14Catalog 4).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 4) ((section14State section14Catalog 4).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
