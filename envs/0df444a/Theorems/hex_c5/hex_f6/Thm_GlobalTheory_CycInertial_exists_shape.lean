-- Prove2me | Theorems.hex_c5.hex_f6.Thm_GlobalTheory_CycInertial_exists_shape
-- name    : GlobalTheory.CycInertial.exists_shape
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:57:43.319075+00:00
-- url     : https://prove2.me/theorems/c5f65eed-bfea-48b1-bf39-fd63910aeeb1
-- title:
--   Cyc Inertial: exists shape
-- statement:
--   The Cyc Inertial construction uses the exists shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L136-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L136-L184

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem GlobalTheory.CycInertial.exists_shape [CharZero K] (w : Valuation K Γ) {l k : ℕ} [Fact l.Prime] (hw : w (l : K) < 1)
    {z : K} (hz : IsPrimitiveRoot z (l ^ (k + 1))) (r s : Algebra.adjoin ℤ ({z} : Set K))
    (hs : s ≠ 0) :
    (∃ r' u : Algebra.adjoin ℤ ({z} : Set K), ¬ gen z - 1 ∣ u ∧ (r : K) / s = r' / u) ∨
    (∃ u s' : Algebra.adjoin ℤ ({z} : Set K), ¬ gen z - 1 ∣ u ∧ s' ≠ 0 ∧
      (r : K) / s = u / ((z - 1) * s')) := by sorry
