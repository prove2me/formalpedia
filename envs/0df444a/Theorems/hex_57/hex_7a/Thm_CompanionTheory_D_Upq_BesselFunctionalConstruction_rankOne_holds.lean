-- Prove2me | Theorems.hex_57.hex_7a.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_rankOne_holds
-- name    : CompanionTheory.D.Upq.BesselFunctionalConstruction.rankOne_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:00:21.766934+00:00
-- url     : https://prove2.me/theorems/577a3b7d-bf11-5ead-ac7d-865891180494
-- title:
--   Bessel Functional Construction: rank One holds
-- statement:
--   The Bessel Functional Construction construction uses the rank One holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/JacquetFunctionalNormalization.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/JacquetFunctionalNormalization.lean#L20-L24

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Mathlib
import Definitions.hex_48.hex_3c.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingL2
import Definitions.hex_42.hex_16.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_FromDS
import Definitions.hex_4a.hex_1d.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_RankOne
import Definitions.hex_00.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecLowPf
import Definitions.hex_35.hex_cf.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_JacquetFunctionalNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.BesselFunctionalConstruction
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP.Jmu

theorem CompanionTheory.D.Upq.BesselFunctionalConstruction.rankOne_holds : RankOne := by sorry
