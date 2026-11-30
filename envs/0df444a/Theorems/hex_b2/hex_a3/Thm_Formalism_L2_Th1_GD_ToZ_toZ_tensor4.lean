-- Prove2me | Theorems.hex_b2.hex_a3.Thm_Formalism_L2_Th1_GD_ToZ_toZ_tensor4
-- name    : Formalism.L2.Th1.GD.ToZ.toZ_tensor4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:44:58.889067+00:00
-- url     : https://prove2.me/theorems/b2a39499-8521-5729-be6b-ca98fec7b45e
-- title:
--   To Z: to Z tensor4
-- statement:
--   The To Z construction uses the to Z tensor4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/HasSubstBlock.lean#L71-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/HasSubstBlock.lean#L71-L107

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

theorem Formalism.L2.Th1.GD.ToZ.toZ_tensor4 {n : Type} [Fintype n] {l linv : PowerSeries K} (h : IsLogPair l linv)
    (T : MvPowerSeries n K) (γ : Matrix (Fin 4 × n) (Fin 4 × n) K) :
    toZ linv (MvPowerSeries.subst (Formalism.L2.Th1.E.matCoord l linv (RingHom.id K) γ)
      (Formalism.L2.Th1.E.tensor4 (MvPowerSeries.subst (fun i => Formalism.InvariantFactorPaths.G7.at1 i l) T))) =
      linSub (fun w w' => γ w w') (tens4 T) := by sorry
