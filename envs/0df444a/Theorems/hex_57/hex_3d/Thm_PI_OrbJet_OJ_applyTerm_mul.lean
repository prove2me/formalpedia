-- Prove2me | Theorems.hex_57.hex_3d.Thm_PI_OrbJet_OJ_applyTerm_mul
-- name    : PI.OrbJet.OJ.applyTerm_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:34.126442+00:00
-- url     : https://prove2.me/theorems/573d46ea-4308-53aa-a779-a16c388bcbfc
-- title:
--   OJ: apply Term mul
-- statement:
--   The OJ construction uses the apply Term mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L169-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L169-L188

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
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
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]

theorem PI.OrbJet.OJ.applyTerm_mul {A1 A2 : Set Lt} (hA : Disjoint A1 A2) {T1 T2 : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]}
    (h1 : SerIn {v | v.1 ∈ A1} T1) (h2 : SerIn {v | v.1 ∈ A2} T2) {μ μ' : XZ Lt N0 N1 →₀ ℕ}
    (hμ : ∀ v, μ v ≠ 0 → xzLetter v ∈ A1) (hμ' : ∀ v, μ' v ≠ 0 → xzLetter v ∈ A2) (c c' : ℤ) :
    applyTerm l (T1 * T2) (μ + μ') (c * c') = applyTerm l T1 μ c * applyTerm l T2 μ' c' := by sorry
