-- Prove2me | Theorems.hex_5a.hex_7b.Thm_Formalism_L2_S_S7_UnfoldingVolume_unfold_eq
-- name    : Formalism.L2.S.S7.UnfoldingVolume.unfold_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:31:23.202521+00:00
-- url     : https://prove2.me/theorems/5a7b2c47-08e6-5a42-ae81-59c841d1d2f0
-- title:
--   Unfolding Volume: unfold eq
-- statement:
--   The Unfolding Volume construction uses the unfold eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/UnfoldingVolume.lean#L109-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/UnfoldingVolume.lean#L109-L130

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_03.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FundamentalDomainTransfer_IsFundamentalDomainOfIsFundDom
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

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
variable (I : AutInst)

theorem Formalism.L2.S.S7.UnfoldingVolume.unfold_eq (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf] (fund : Set I.GA)
    (hfund : I.IsFundDom (I.muA μf) fund) (ys : Finset I.Gf) (hys : ClassReps I ys) (D : I.Gf → Set I.Ginf)
    (hD : ∀ y ∈ ys, IsFundInf I y (muInf I) (D y)) :
    I.muA μf fund = μf I.Kset * ∑ y ∈ ys, muInf I (D y) := by sorry
