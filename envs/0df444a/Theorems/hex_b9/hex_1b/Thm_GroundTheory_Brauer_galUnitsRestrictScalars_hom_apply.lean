-- Prove2me | Theorems.hex_b9.hex_1b.Thm_GroundTheory_Brauer_galUnitsRestrictScalars_hom_apply
-- name    : GroundTheory.Brauer.galUnitsRestrictScalars_hom_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:22:58.04825+00:00
-- url     : https://prove2.me/theorems/b91bcc43-430f-5585-b98e-1165439a7d44
-- title:
--   Brauer: gal Units Restrict Scalars hom apply
-- statement:
--   The Brauer construction uses the gal Units Restrict Scalars hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/BaseChangeRestriction.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/BaseChangeRestriction.lean#L94-L96

import Mathlib
import Definitions.hex_d9.hex_b5.Def_GroundTheory_Brauer_AbsoluteGalois
import Definitions.hex_02.hex_97.Def_GroundTheory_Brauer_BaseChangeCentralizer
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Brauer
open CategoryTheory groupCohomology GroundTheory.ProfCoh
universe u
variable {K Ks : Type u} [Field K] [Field Ks] [Algebra K Ks]

theorem GroundTheory.Brauer.galUnitsRestrictScalars_hom_apply (E : IntermediateField K Ks) (x : Additive Ksˣ) :
    (galUnitsRestrictScalars E).hom x = x := by sorry

attribute [defeq] GroundTheory.Brauer.galUnitsRestrictScalars_hom_apply
