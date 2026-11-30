-- Prove2me | Theorems.hex_a7.hex_f0.Thm_Freiman_section14_s0004_plan0001_specs_all
-- name    : Freiman.section14_s0004_plan0001_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T03:13:02.047006+00:00
-- url     : https://prove2.me/theorems/a7f0d378-cbf2-4b69-9481-0fdc0599f4a9
-- title:
--   Freiman.section14_s0004_plan0001_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 4).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 4) ((section14State section14Catalog 4).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_plan0001_specs_all : ∀ gs ∈ ((section14State section14Catalog 4).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 4) ((section14State section14Catalog 4).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
