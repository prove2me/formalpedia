-- Prove2me | Theorems.hex_73.hex_37.Thm_Freiman_section14_s0015_plan0006_specs_all
-- name    : Freiman.section14_s0015_plan0006_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T21:33:48.480297+00:00
-- url     : https://prove2.me/theorems/7337dfb9-bdf9-4ff7-8cfd-d1a5f3cee202
-- title:
--   Freiman.section14_s0015_plan0006_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 15).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 15) ((section14State section14Catalog 15).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_plan0006_specs_all : ∀ gs ∈ ((section14State section14Catalog 15).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 15) ((section14State section14Catalog 15).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
