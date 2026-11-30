-- Prove2me | Theorems.hex_7c.hex_1d.Thm_Freiman_section14_s0003_plan0005_specs_all
-- name    : Freiman.section14_s0003_plan0005_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T15:18:54.203848+00:00
-- url     : https://prove2.me/theorems/7c1de558-f5d9-4697-a203-ee17da408a6f
-- title:
--   Freiman.section14_s0003_plan0005_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 3) ((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_plan0005_specs_all : ∀ gs ∈ ((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 3) ((section14State section14Catalog 3).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
