-- Prove2me | Theorems.hex_4f.hex_e7.Thm_LateralTheory_EtaleFoundations_etale_sheaf_sections_glue_of_forget_isSheaf
-- name    : LateralTheory.EtaleFoundations.etale_sheaf_sections_glue_of_forget_isSheaf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:23:21.824436+00:00
-- url     : https://prove2.me/theorems/4fe7b344-5088-5845-88db-48420a81f808
-- title:
--   Etale Foundations: etale sheaf sections glue of forget is Sheaf
-- statement:
--   The Etale Foundations construction uses the etale sheaf sections glue of forget is Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafSectionsGlueOfForgetIsSheaf.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafSectionsGlueOfForgetIsSheaf.lean#L15-L30

import Definitions.hex_50.hex_04.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsSeparatedAndGlue
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_sheaf_sections_glue_of_forget_isSheaf : EtaleSheafSectionsSeparatedAndGlue := by sorry
