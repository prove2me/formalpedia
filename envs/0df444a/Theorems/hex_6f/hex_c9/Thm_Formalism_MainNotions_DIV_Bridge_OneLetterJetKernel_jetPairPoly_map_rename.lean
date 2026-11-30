-- Prove2me | Theorems.hex_6f.hex_c9.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetPairPoly_map_rename
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetPairPoly_map_rename
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:27:39.023202+00:00
-- url     : https://prove2.me/theorems/6fc9b599-ea0a-5dfb-a980-e288289f35bc
-- title:
--   One Letter Jet Kernel: jet Pair Poly map rename
-- statement:
--   The One Letter Jet Kernel construction uses the jet Pair Poly map rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L333-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L333-L342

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

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetPairPoly_map_rename {K : Type} [Field K] {σ τ ι : Type} (ρ : σ → τ)
    (P : MvPolynomial ι (MvPolynomial σ K)) (Th : MvPowerSeries ι K) :
    jetPairPoly (MvPolynomial.map (MvPolynomial.rename ρ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K).toRingHom P) Th =
      MvPolynomial.rename ρ (jetPairPoly P Th) := by sorry
