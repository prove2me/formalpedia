-- Prove2me | Theorems.hex_bc.hex_0c.Thm_Freiman_section14_s0002_plan0000_specs_all
-- name    : Freiman.section14_s0002_plan0000_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:33:00.392461+00:00
-- url     : https://prove2.me/theorems/bc0c55b5-be9a-4ce3-940a-511b35d34a23
-- title:
--   Freiman.section14_s0002_plan0000_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 2).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 2) ((section14State section14Catalog 2).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_plan0000_specs_all : ∀ gs ∈ ((section14State section14Catalog 2).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 2) ((section14State section14Catalog 2).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
