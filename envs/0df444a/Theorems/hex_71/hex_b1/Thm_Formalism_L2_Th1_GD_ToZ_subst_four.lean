-- Prove2me | Theorems.hex_71.hex_b1.Thm_Formalism_L2_Th1_GD_ToZ_subst_four
-- name    : Formalism.L2.Th1.GD.ToZ.subst_four
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:50:05.286982+00:00
-- url     : https://prove2.me/theorems/71b1bb9b-ce97-4aaf-8d46-f039283c9c58
-- title:
--   To Z: subst four
-- statement:
--   The To Z construction uses the subst four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/HasSubstBlock.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/HasSubstBlock.lean#L27-L38

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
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

theorem Formalism.L2.Th1.GD.ToZ.subst_four {n m : Type} [Finite n] {b : Fin 4 × n → MvPowerSeries m K}
    (hb : MvPowerSeries.HasSubst b) (f : MvPowerSeries n K) :
    MvPowerSeries.subst b
      (∏ a : Fin 4, MvPowerSeries.subst
        (fun i => (MvPowerSeries.X (a, i) : MvPowerSeries (Fin 4 × n) K)) f) =
      ∏ a : Fin 4, MvPowerSeries.subst (fun i => b (a, i)) f := by sorry
