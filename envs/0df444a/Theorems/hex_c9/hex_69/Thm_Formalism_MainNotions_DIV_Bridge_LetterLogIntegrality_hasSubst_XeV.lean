-- Prove2me | Theorems.hex_c9.hex_69.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_hasSubst_XeV
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.hasSubst_XeV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:30:04.918668+00:00
-- url     : https://prove2.me/theorems/c969b3d7-45d7-4800-98a6-0b18573f4665
-- title:
--   Letter Log Integrality: has Subst Xe V
-- statement:
--   The Letter Log Integrality construction uses the has Subst Xe V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L128-L130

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

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.hasSubst_XeV (l d : ℕ) [Fact l.Prime] [NeZero d] :
    MvPowerSeries.HasSubst (fun u : Bool × ZMod d => (MvPowerSeries.X (eV d u) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l])) := by sorry
