-- Prove2me | Theorems.hex_6d.hex_59.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetPairPoly_subst_CX
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetPairPoly_subst_CX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:26:17.187056+00:00
-- url     : https://prove2.me/theorems/6d59a361-3252-5349-a6a3-5eb0c68a9bc2
-- title:
--   One Letter Jet Kernel: jet Pair Poly subst CX
-- statement:
--   The One Letter Jet Kernel construction uses the jet Pair Poly subst CX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L375-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L375-L387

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

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetPairPoly_subst_CX {K : Type} [Field K] {σ ι : Type} [Finite ι]
    (P : MvPolynomial ι (MvPolynomial σ K)) (D : ℕ) (hP : P.IsHomogeneous D) (Th : MvPowerSeries ι K) (ep : K) :
    jetPairPoly P (MvPowerSeries.subst (fun v => MvPowerSeries.C ep * (MvPowerSeries.X v : MvPowerSeries ι K)) Th) =
      MvPolynomial.C (ep ^ D) * jetPairPoly P Th := by sorry
