-- Prove2me | Theorems.hex_7d.hex_97.Thm_Freiman_section14_s0011_plan0005_specs_0000_0016
-- name    : Freiman.section14_s0011_plan0005_specs_0000_0016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T11:59:06.56982+00:00
-- url     : https://prove2.me/theorems/7d9779e7-f22e-499a-9566-c16a844edd25
-- title:
--   Freiman.section14_s0011_plan0005_specs_0000_0016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 11).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_plan0005_specs_0000_0016 : ∀ gs ∈ (((section14State section14Catalog 11).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 16, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
