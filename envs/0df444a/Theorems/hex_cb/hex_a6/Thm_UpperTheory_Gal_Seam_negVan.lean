-- Prove2me | Theorems.hex_cb.hex_a6.Thm_UpperTheory_Gal_Seam_negVan
-- name    : UpperTheory.Gal.Seam.negVan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:53:03.084013+00:00
-- url     : https://prove2.me/theorems/cba6ef04-6c67-5e16-bf27-d9752875d2c4
-- title:
--   Seam: neg Van
-- statement:
--   The Seam construction uses the neg Van property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/NegVan.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/NegVan.lean#L27-L36

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_51.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_NegVan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.Seam

theorem UpperTheory.Gal.Seam.negVan :
    NegVan := by sorry
