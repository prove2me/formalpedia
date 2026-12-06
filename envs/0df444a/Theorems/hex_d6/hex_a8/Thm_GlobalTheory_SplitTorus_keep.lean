-- Prove2me | Theorems.hex_d6.hex_a8.Thm_GlobalTheory_SplitTorus_keep
-- name    : GlobalTheory.SplitTorus.keep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:21:57.259743+00:00
-- url     : https://prove2.me/theorems/d6a8590a-558d-53dd-90f1-8ddc4ef2faa7
-- title:
--   Split Torus: keep
-- statement:
--   The Split Torus construction uses the keep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L162-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L162-L177

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.SplitTorus.keep {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0)
    {c : ℂ} (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (d d' : Fin n → ℂ) (hd : ∀ a, a ≠ p → a ≠ q → d a = 1) (hd' : ∀ a, a ≠ p → a ≠ q → d' a = 1)
    (hdd : ∀ a, d a * d' a = 1) (M : Matrix (Fin n) (Fin n) ℂ) (hMd : M = P * diagonal d * P⁻¹)
    (hM : Mᴴ * Jm ε * M = Jm ε) (y : Fin n → ℂ) (hy : bJ ε (P *ᵥ Pi.single p 1) y = 0) :
    (∃ s : ℂ, M *ᵥ y = y + s • (P *ᵥ Pi.single p 1)) ∧
      ∃ s : ℂ, Mᴴ *ᵥ y = y + s • (P *ᵥ Pi.single p 1) := by sorry
