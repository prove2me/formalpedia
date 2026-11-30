-- Prove2me | Theorems.hex_97.hex_ef.Thm_LateralTheory_EtaleFoundations_sec_glue_forget_isSheaf
-- name    : LateralTheory.EtaleFoundations.sec_glue_forget_isSheaf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:23:22.374951+00:00
-- url     : https://prove2.me/theorems/97efeb58-56f2-5a1d-8ce4-7faa43c8f714
-- title:
--   Etale Foundations: sec glue forget is Sheaf
-- statement:
--   The Etale Foundations construction uses the sec glue forget is Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafSectionsGlueOfForgetIsSheaf.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafSectionsGlueOfForgetIsSheaf.lean#L7-L13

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

theorem LateralTheory.EtaleFoundations.sec_glue_forget_isSheaf (R : Type) [CommRing R] (F : Shv R) :
    Presieve.IsSheaf Scheme.etaleTopology.{0} (F.obj ⋙ forget (ModuleCat.{1} (ULift.{1} R))) := by sorry
