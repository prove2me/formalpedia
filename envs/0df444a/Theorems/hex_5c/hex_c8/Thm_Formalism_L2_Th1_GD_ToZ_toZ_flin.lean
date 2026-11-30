-- Prove2me | Theorems.hex_5c.hex_c8.Thm_Formalism_L2_Th1_GD_ToZ_toZ_flin
-- name    : Formalism.L2.Th1.GD.ToZ.toZ_flin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:44:55.868644+00:00
-- url     : https://prove2.me/theorems/5cc85829-c17b-5272-b9ae-64db0a3cd18d
-- title:
--   To Z: to Z flin
-- statement:
--   The To Z construction uses the to Z flin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/HasSubstBlock.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/HasSubstBlock.lean#L55-L69

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G (linSub toZ phSum tens4 inBlock)
open Formalism.G (unitBall)
open Formalism.L2.Th1.GD.ToZ
variable {K : Type} [Field K]

theorem Formalism.L2.Th1.GD.ToZ.toZ_flin {m : Type} [Fintype m] {l linv : PowerSeries K}
    (hl0 : PowerSeries.constantCoeff l = 0) (hv0 : PowerSeries.constantCoeff linv = 0)
    (hlv : PowerSeries.subst linv l = PowerSeries.X) (c : m → K) :
    toZ linv (flin l linv c (fun w' => (MvPowerSeries.X w' : MvPowerSeries m K))) =
      PowerSeries.subst (∑ x, MvPowerSeries.C (c x) * MvPowerSeries.X x : MvPowerSeries m K) linv := by sorry
