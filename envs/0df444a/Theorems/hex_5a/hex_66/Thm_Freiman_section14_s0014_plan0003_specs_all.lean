-- Prove2me | Theorems.hex_5a.hex_66.Thm_Freiman_section14_s0014_plan0003_specs_all
-- name    : Freiman.section14_s0014_plan0003_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T03:05:35.653986+00:00
-- url     : https://prove2.me/theorems/5a661a86-d333-4dcc-9b1d-bc1753cf00ac
-- title:
--   Freiman.section14_s0014_plan0003_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 14).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 14) ((section14State section14Catalog 14).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_plan0003_specs_all : ∀ gs ∈ ((section14State section14Catalog 14).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 14) ((section14State section14Catalog 14).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
