-- Prove2me | Theorems.hex_5d.hex_f7.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_cobY_eq
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.cobY_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:29:03.668321+00:00
-- url     : https://prove2.me/theorems/5df7945e-188f-44ec-a702-f0b4e13fd8e4
-- title:
--   Letter Log Integrality: cob Y eq
-- statement:
--   The Letter Log Integrality construction uses the cob Y eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L174-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L174-L214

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

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.cobY_eq (l d : ℕ) [Fact l.Prime] [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l]) :
    product_zeroth_first_parts.cobY l d be = MvPowerSeries.subst (fun u : Bool × ZMod d => (MvPowerSeries.X (eV d u) :
      MvPowerSeries (ZMod d × Fin 2) ℂ_[l])) (de2 be) := by sorry
