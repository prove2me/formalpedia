-- Prove2me | Theorems.hex_b0.hex_b2.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_frob_RN
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.frob_RN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:22.978131+00:00
-- url     : https://prove2.me/theorems/b0b26608-3cbc-537a-994c-ad4d884d9fef
-- title:
--   One Letter Jet Kernel: frob RN
-- statement:
--   The One Letter Jet Kernel construction uses the frob RN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L603-L649
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L603-L649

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

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.frob_RN {N : ℕ} (hcop : Nat.Coprime l N) (hl2 : l ≠ 2) {z : ℂ_[l]} (hz : z ∈ RN l N) :
    ∃ r ∈ RN l N, z ^ (l ^ Nat.totient N) - z = (l : ℂ_[l]) * r := by sorry
