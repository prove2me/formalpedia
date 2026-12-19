-- Prove2me | Theorems.hex_7b.hex_9d.Thm_UpperTheory_V_Pr_automorphy_rank_three_of_endomorphisms
-- name    : UpperTheory.V.Pr.automorphy_rank_three_of_endomorphisms
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:11:03.816408+00:00
-- url     : https://prove2.me/theorems/7b9d46af-c17a-5e52-bbb5-e54554d40350
-- title:
--   Pr: automorphy rank three of endomorphisms
-- statement:
--   The Pr construction uses the automorphy rank three of endomorphisms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/GdMain.lean#L93-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/GdMain.lean#L93-L129

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_f7.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GfResZpow
import Definitions.hex_ef.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_MatIrrOpenGd
import Definitions.hex_cf.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_WeightZeroAlgebraLeEntryAlgebra
import Definitions.hex_06.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatLoc
import Definitions.hex_95.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ConjTor
import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
import Definitions.hex_75.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatIrr
import Definitions.hex_78.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GdMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V

theorem UpperTheory.V.Pr.automorphy_rank_three_of_endomorphisms :
    Loc.LocalPublishedTheorems → GdEnd → AutomorphyUnramifiedCoefficients := by sorry
