-- Prove2me | Theorems.hex_8f.hex_f8.Thm_UpperTheory_V_Th_rigPtOf
-- name    : UpperTheory.V.Th.rigPtOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:59:36.716413+00:00
-- url     : https://prove2.me/theorems/8ff80e98-e00e-5023-8df0-aa4ebc34296f
-- title:
--   Th: rig Pt Of
-- statement:
--   The Th construction uses the rig Pt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/RigPtOf.lean#L331-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/RigPtOf.lean#L331-L432

import Definitions.hex_82.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_LinkedRig
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_NiceSmall
import Definitions.hex_35.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_AutPtOf
import Definitions.hex_7a.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GoodPtOf
import Definitions.hex_22.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PxIsCont
import Definitions.hex_66.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_OrbitCount
import Definitions.hex_a3.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CrDefs
import Definitions.hex_3b.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FlagLoc
import Definitions.hex_f7.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoAdicCont
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_60.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_Factor
import Definitions.hex_39.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_RigPtOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Pr
  UpperTheory.V.Th

theorem UpperTheory.V.Th.rigPtOf :
    GlobalTheory.Published.GlobalArtinReciprocity → AdL → RigPtOf := by sorry
