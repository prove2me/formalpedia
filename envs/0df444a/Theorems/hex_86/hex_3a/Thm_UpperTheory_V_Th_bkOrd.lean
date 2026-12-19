-- Prove2me | Theorems.hex_86.hex_3a.Thm_UpperTheory_V_Th_bkOrd
-- name    : UpperTheory.V.Th.bkOrd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T17:34:08.992577+00:00
-- url     : https://prove2.me/theorems/863a2508-8fb2-589b-857f-9efa04cb03a8
-- title:
--   Th: bk Ord
-- statement:
--   The Th construction uses the bk Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/CornerStable.lean#L373-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/CornerStable.lean#L373-L436

import Definitions.hex_d8.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_ContinuousSubActions_ContActionSub
import Definitions.hex_7a.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualInclUnit
import Definitions.hex_ce.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SnocZeroLastCoordinateLast
import Definitions.hex_4f.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmHom
import Definitions.hex_46.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsNeOne
import Definitions.hex_d0.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsIntBasis
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_bc.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_CornerStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.HV GlobalTheory.GalOfCusp UpperTheory.V.Th
open UpperTheory.V.Th.OrdinaryBlock

theorem UpperTheory.V.Th.bkOrd :
    Loc.LocalPublishedTheorems → BkOrd := by sorry
