-- Prove2me | Theorems.hex_58.hex_42.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_norm_adjoin
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.norm_adjoin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:18:09.217259+00:00
-- url     : https://prove2.me/theorems/5842db2d-0fe5-5549-8b95-0c5d8b441109
-- title:
--   One Letter Jet Kernel: norm adjoin
-- statement:
--   The One Letter Jet Kernel construction uses the norm adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L830-L838
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L830-L838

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
variable (l : ℕ) [Fact l.Prime]

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.norm_adjoin (hl2 : l ≠ 2) {y : ℂ_[l]} (hy : y ∈ Algebra.adjoin ℚ_[l] (product_zeroth_first_parts.rootsPrimeTo l))
    (hy0 : y ≠ 0) : ∃ k : ℤ, ‖y‖ = ‖(l : ℂ_[l])‖ ^ k := by sorry
