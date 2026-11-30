-- Prove2me | Theorems.hex_cb.hex_7c.Thm_Formalism_DworkPowerSeriesWeights_OneGauss_subst_thetaOne
-- name    : Formalism.DworkPowerSeriesWeights.OneGauss.subst_thetaOne
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:53:36.936269+00:00
-- url     : https://prove2.me/theorems/cb7c13e3-dd4b-4d7e-9bee-8ab41fc0d0f8
-- title:
--   One Gauss: subst theta One
-- statement:
--   The One Gauss construction uses the subst theta One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/OneGauss.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/OneGauss.lean#L118-L128

import Definitions.hex_8c.hex_05.Def_Formalism_GaussJetBounds_StatementU
import Definitions.hex_bf.hex_33.Def_Formalism_GaussJetBounds_OneLetterRadius
import Definitions.hex_dd.hex_e6.Def_Formalism_GaussJetBounds_MonoShapeTop
import Definitions.hex_80.hex_12.Def_Formalism_GaussJetBounds_GaussJetProofs_GField
import Definitions.hex_90.hex_a1.Def_Formalism_GaussJetBounds_GaussJetProofs_Transfer
import Definitions.hex_7d.hex_f4.Def_Formalism_GaussJetBounds_GaussJetProofs_FJEval
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_19.hex_b5.Def_Formalism_GaussJetBounds_GaussJetProofs_Labels
import Definitions.hex_34.hex_ae.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAOp
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs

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
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds
open Formalism.DworkPowerSeriesWeights.OneGauss
variable {K : Type} [NormedField K] [CharZero K] {N0 N1 : ℕ}

theorem Formalism.DworkPowerSeriesWeights.OneGauss.subst_thetaOne {ι : Type} {a : Fin N0 × Fin N1 → MvPowerSeries ι K}
    (hs : MvPowerSeries.HasSubst a)
    (g : Fin N0 × Fin N1 → MvPowerSeries (Fin N0 × Fin N1) K)
    (U : MvPowerSeries (Fin N0 × Fin N1) K) (sgn ep : K) (be : MvPowerSeries (ZMod 2) K)
    (hbe : MvPowerSeries.constantCoeff be = 0) :
    MvPowerSeries.subst a (thetaOne g U sgn ep be) =
      MvPowerSeries.subst a (MvPowerSeries.subst g U) * _root_.Formalism.DworkPowerSeriesWeights.mvExp (expo a sgn ep be) := by sorry
