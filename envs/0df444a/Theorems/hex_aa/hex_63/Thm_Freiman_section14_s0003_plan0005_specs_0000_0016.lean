-- Prove2me | Theorems.hex_aa.hex_63.Thm_Freiman_section14_s0003_plan0005_specs_0000_0016
-- name    : Freiman.section14_s0003_plan0005_specs_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T12:01:28.633715+00:00
-- url     : https://prove2.me/theorems/aa63c856-04d0-449c-a5a3-aafac2e984c5
-- title:
--   Freiman.section14_s0003_plan0005_specs_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 3) ((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_plan0005_specs_0000_0016 : ∀ gs ∈ (((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 3) ((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
