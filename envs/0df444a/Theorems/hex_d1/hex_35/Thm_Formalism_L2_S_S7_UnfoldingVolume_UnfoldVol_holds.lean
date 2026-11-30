-- Prove2me | Theorems.hex_d1.hex_35.Thm_Formalism_L2_S_S7_UnfoldingVolume_UnfoldVol_holds
-- name    : Formalism.L2.S.S7.UnfoldingVolume.UnfoldVol_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:57:06.587103+00:00
-- url     : https://prove2.me/theorems/d1357293-0c4f-4027-954e-94948c4d9488
-- title:
--   Unfolding Volume: Unfold Vol holds
-- statement:
--   The Unfolding Volume construction uses the Unfold Vol holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/UnfoldingVolume.lean#L175-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/UnfoldingVolume.lean#L175-L179

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_03.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FundamentalDomainTransfer_IsFundamentalDomainOfIsFundDom
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.FundamentalDomainUnfolding
open scoped ENNReal Pointwise Classical
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.UnfoldingVolume

theorem Formalism.L2.S.S7.UnfoldingVolume.UnfoldVol_holds (hB : Formalism.L2.SG.LitS.BorelClassFinite) (hE : FundInfExists) : UnfoldVol := by sorry
