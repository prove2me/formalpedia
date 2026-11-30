-- Prove2me | Theorems.hex_49.hex_57.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_prod_X_rename
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.prod_X_rename
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:22:20.745264+00:00
-- url     : https://prove2.me/theorems/4957f50e-485b-4dd5-94c1-406eff6a0b41
-- title:
--   Letter Log Integrality: prod X rename
-- statement:
--   The Letter Log Integrality construction uses the prod X rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L83-L86

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.prod_X_rename {σ τ K : Type} [Field K] [DecidableEq τ] (r : σ ≃ τ) (d : σ →₀ ℕ) :
    (d.prod fun w k => (MvPowerSeries.X (r w) : MvPowerSeries τ K) ^ k) =
      MvPowerSeries.monomial (Finsupp.equivMapDomain r d) 1 := by sorry
