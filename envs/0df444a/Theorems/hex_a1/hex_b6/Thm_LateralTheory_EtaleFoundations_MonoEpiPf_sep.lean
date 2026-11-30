-- Prove2me | Theorems.hex_a1.hex_b6.Thm_LateralTheory_EtaleFoundations_MonoEpiPf_sep
-- name    : LateralTheory.EtaleFoundations.MonoEpiPf.sep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:21:50.067661+00:00
-- url     : https://prove2.me/theorems/a1b6ece4-337e-5f86-89ba-3819b4853b55
-- title:
--   Mono Epi Pf: sep
-- statement:
--   The Mono Epi Pf construction uses the sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L9-L20

import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_38.hex_7e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiIffSectionsOfSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MonoEpiPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.MonoEpiPf.sep {F : Shv R} {U : Scheme.{0}} (a : Sec F U)
    (h : Loc U fun _ g => Sec.res g a = 0) : a = 0 := by sorry
