-- Prove2me | Theorems.hex_a1.hex_45.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_coeff_subst_CX
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.coeff_subst_CX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:20.169716+00:00
-- url     : https://prove2.me/theorems/a145d3f4-5c91-5ecc-bd3d-e309166fe876
-- title:
--   One Letter Jet Kernel: coeff subst CX
-- statement:
--   The One Letter Jet Kernel construction uses the coeff subst CX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L362-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L362-L373

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.coeff_subst_CX {σ : Type} [Finite σ] {K : Type} [CommRing K] (ep : K) (f : MvPowerSeries σ K)
    (κ : σ →₀ ℕ) :
    MvPowerSeries.coeff κ (MvPowerSeries.subst
      (fun v => MvPowerSeries.C ep * (MvPowerSeries.X v : MvPowerSeries σ K)) f) =
      ep ^ κ.degree * MvPowerSeries.coeff κ f := by sorry
