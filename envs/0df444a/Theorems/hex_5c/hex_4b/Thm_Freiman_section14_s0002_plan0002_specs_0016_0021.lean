-- Prove2me | Theorems.hex_5c.hex_4b.Thm_Freiman_section14_s0002_plan0002_specs_0016_0021
-- name    : Freiman.section14_s0002_plan0002_specs_0016_0021
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T03:58:32.975746+00:00
-- url     : https://prove2.me/theorems/5c4b6dcd-74fd-485b-a185-9ad320c8c024
-- title:
--   Freiman.section14_s0002_plan0002_specs_0016_0021
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 2).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 5, section14SpecValid section14Catalog (section14State section14Catalog 2) ((section14State section14Catalog 2).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_plan0002_specs_0016_0021 : ∀ gs ∈ (((section14State section14Catalog 2).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 5, section14SpecValid section14Catalog (section14State section14Catalog 2) ((section14State section14Catalog 2).plans[2]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
