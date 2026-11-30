-- Prove2me | Theorems.hex_b4.hex_73.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_dvd_of_norm_lt_one
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.dvd_of_norm_lt_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:21.960121+00:00
-- url     : https://prove2.me/theorems/b4739830-6c70-56d8-a022-db7ffd8028f3
-- title:
--   One Letter Jet Kernel: dvd of norm lt one
-- statement:
--   The One Letter Jet Kernel construction uses the dvd of norm lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L724-L748
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L724-L748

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

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.dvd_of_norm_lt_one {N : ℕ} (hN : 0 < N) (hcop : Nat.Coprime l N) (hl2 : l ≠ 2) {z : ℂ_[l]}
    (hz : z ∈ RN l N) (hz1 : ‖z‖ < 1) : ∃ r ∈ RN l N, z = (l : ℂ_[l]) * r := by sorry
