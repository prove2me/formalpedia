-- Prove2me | Theorems.hex_6b.hex_d1.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_jetLogG_cc
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.jetLogG_cc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:38:15.000604+00:00
-- url     : https://prove2.me/theorems/6bd15545-2825-5e17-939d-a6cbba173cc1
-- title:
--   Letter Log Integrality: jet Log G cc
-- statement:
--   The Letter Log Integrality construction uses the jet Log G cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L253-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L253-L259

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.jetLogG_cc (l d : ℕ) [Fact l.Prime] [NeZero d] (v : ZMod d × Fin 2) :
    MvPowerSeries.constantCoeff (Formalism.BasicNotions.jetLogG l d (β := Fin 2) v) = 0 := by sorry
