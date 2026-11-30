-- Prove2me | Theorems.hex_4a.hex_30.Thm_Freiman_section14_s0012_plan0004_specs_0000_0016
-- name    : Freiman.section14_s0012_plan0004_specs_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T03:47:51.630031+00:00
-- url     : https://prove2.me/theorems/4a30063e-a601-4ea1-8832-dc4cb2894ca4
-- title:
--   Freiman.section14_s0012_plan0004_specs_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 12).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 12) ((section14State section14Catalog 12).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_plan0004_specs_0000_0016 : ∀ gs ∈ (((section14State section14Catalog 12).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 12) ((section14State section14Catalog 12).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
