-- Prove2me | Theorems.hex_81.hex_fc.Thm_PI_OrbJet_OJ_applyTerm_rename
-- name    : PI.OrbJet.OJ.applyTerm_rename
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:35.016232+00:00
-- url     : https://prove2.me/theorems/81fca9d3-bee7-5532-bfec-33e1f64d8abc
-- title:
--   OJ: apply Term rename
-- statement:
--   The OJ construction uses the apply Term rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L80-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L80-L88

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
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
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt Lt' : Type} {N0 N1 : ℕ}
variable [Fintype Lt] [DecidableEq Lt] [Fintype Lt'] [DecidableEq Lt'] (l : ℕ) [Fact l.Prime]

theorem PI.OrbJet.OJ.applyTerm_rename (φ : Lt ↪ Lt') (T : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l])
    (μ : XZ Lt N0 N1 →₀ ℕ) (c : ℤ) :
    applyTerm l (MvPowerSeries.rename (pEmb φ (Fin N0 × Fin N1)) T) (Finsupp.embDomain (xzEmb φ) μ) c =
      MvPolynomial.rename (pEmb φ (ℕ × Fin N0)) (applyTerm l T μ c) := by sorry
