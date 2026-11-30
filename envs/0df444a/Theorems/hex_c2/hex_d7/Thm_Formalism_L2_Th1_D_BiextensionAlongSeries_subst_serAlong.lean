-- Prove2me | Theorems.hex_c2.hex_d7.Thm_Formalism_L2_Th1_D_BiextensionAlongSeries_subst_serAlong
-- name    : Formalism.L2.Th1.D.BiextensionAlongSeries.subst_serAlong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T06:47:20.169967+00:00
-- url     : https://prove2.me/theorems/c2d70800-6dcd-42ff-b09a-064604f4ec6d
-- title:
--   Biextension Along Series: subst ser Along
-- statement:
--   The Biextension Along Series construction uses the subst ser Along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/BiextensionRelationOfExpSpec.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/BiextensionRelationOfExpSpec.lean#L26-L31

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_70.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_RelativeThetaFactorization
import Definitions.hex_2e.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_BiextensionOfExpSpec
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_BiextensionPointsOfExpSpec
import Definitions.hex_5f.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_BiextensionRelationOfExpSpec
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add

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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus entLog bSum linSub idM ZV serAlong)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK IsLawOfLog mvExp_add)
open MvPowerSeries
open Pair
open Formalism.L2.Th1.D.BiextensionAlongSeries
variable {K : Type} [Field K]

theorem Formalism.L2.Th1.D.BiextensionAlongSeries.subst_serAlong {ι κ μ : Type} [Finite ι] (e : ι → κ) {Y : κ → MvPowerSeries μ K}
    (hY : HasSubst Y) (f : MvPowerSeries ι K) :
    subst Y (serAlong e f) = subst (fun i => Y (e i)) f := by sorry
