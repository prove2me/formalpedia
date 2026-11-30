-- Prove2me | Theorems.hex_a8.hex_ee.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_jetLog_rename
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.jetLog_rename
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:31:58.572708+00:00
-- url     : https://prove2.me/theorems/a8ee178d-c7d0-4b86-8734-89f6e597943b
-- title:
--   Letter Log Integrality: jet Log rename
-- statement:
--   The Letter Log Integrality construction uses the jet Log rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L216-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L216-L243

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

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.jetLog_rename (l d : ℕ) [Fact l.Prime] [NeZero d] (u : Bool × ZMod d) :
    MvPowerSeries.subst (fun w : ZMod d × Fin 2 => (MvPowerSeries.X ((eV d).symm w) : MvPowerSeries (V2 d) ℂ_[l]))
      (Formalism.BasicNotions.jetLogG l d (β := Fin 2) (eV d u)) = letterLog (K := ℂ_[l]) l u := by sorry
