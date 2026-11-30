-- Prove2me | Theorems.hex_7b.hex_b6.Thm_PI_OrbJet_OJ_applyAt0_rename
-- name    : PI.OrbJet.OJ.applyAt0_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:24:38.165102+00:00
-- url     : https://prove2.me/theorems/7bb652ff-6618-539a-b76c-9a9929fa7cd5
-- title:
--   OJ: apply At0 rename
-- statement:
--   The OJ construction uses the apply At0 rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L90-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L90-L100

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

theorem PI.OrbJet.OJ.applyAt0_rename (φ : Lt ↪ Lt') (T : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l])
    (P : MvPolynomial (XZ Lt N0 N1) ℤ) :
    applyAt0 N0 N1 l (MvPowerSeries.rename (pEmb φ (Fin N0 × Fin N1)) T) (MvPolynomial.rename (xzMap φ) P) =
      MvPolynomial.rename (pEmb φ (ℕ × Fin N0)) (applyAt0 N0 N1 l T P) := by sorry
