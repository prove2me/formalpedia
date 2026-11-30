-- Prove2me | Theorems.hex_96.hex_e1.Thm_Freiman_section14_s0008_plan0004_specs_all
-- name    : Freiman.section14_s0008_plan0004_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T08:16:30.777763+00:00
-- url     : https://prove2.me/theorems/96e1225d-a4d0-48e3-bd5b-53ac04a48ad5
-- title:
--   Freiman.section14_s0008_plan0004_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 8) ((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_plan0004_specs_all : ∀ gs ∈ ((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 8) ((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
