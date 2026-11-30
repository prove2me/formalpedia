-- Prove2me | Theorems.hex_b6.hex_26.Thm_Formalism_MainNotions_DIV_Lemmas_OrbitEntryBounds_orbit_restriction_at_conjugate
-- name    : Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds.orbit_restriction_at_conjugate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:00:12.850748+00:00
-- url     : https://prove2.me/theorems/b626c6e0-f00b-5580-9da2-dc25267da99d
-- title:
--   Orbit Entry Bounds: orbit restriction at conjugate
-- statement:
--   The Orbit Entry Bounds construction uses the orbit restriction at conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/OrbitEntryBounds.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/OrbitEntryBounds.lean#L30-L31

import Definitions.hex_20.hex_a3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbAddUp
import Definitions.hex_b4.hex_f3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbAddOne
import Definitions.hex_1c.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbRestr
import Definitions.hex_e3.hex_ef.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbRestrOne
import Definitions.hex_3a.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EntAtD
import Definitions.hex_c7.hex_e1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumOrbC
import Definitions.hex_17.hex_ab.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbBoundF
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_0b.hex_81.Def_Development_AutomorphicArithmetic_OrbitLabellings_KvalGeThetaOfShape
import Definitions.hex_77.hex_78.Def_Development_AutomorphicArithmetic_OrbitLabellings_FInertSubEatILeOrbitAverageSubErrors
import Definitions.hex_92.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_OrbitEntryBounds
import Theorems.hex_a7.hex_eb.Thm_PI_OrbAddOne
import Theorems.hex_6d.hex_84.Thm_PI_OrbAddUp
import Theorems.hex_00.hex_db.Thm_PI_OrbBoundF
import Theorems.hex_34.hex_06.Thm_PI_OrbRestr
import Theorems.hex_43.hex_86.Thm_PI_OrbRestrOne
import Theorems.hex_f7.hex_a4.Thm_PI_SumOrbC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Lemmas Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces

theorem Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds.orbit_restriction_at_conjugate (D : D7) (E : OrbitPlaces.Ent D) : OrbitPlaces.OrbitRestrictionAtConjugate E := by sorry
