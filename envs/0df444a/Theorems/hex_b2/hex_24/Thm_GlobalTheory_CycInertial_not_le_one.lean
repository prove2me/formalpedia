-- Prove2me | Theorems.hex_b2.hex_24.Thm_GlobalTheory_CycInertial_not_le_one
-- name    : GlobalTheory.CycInertial.not_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:57:21.216573+00:00
-- url     : https://prove2.me/theorems/b224d506-4330-4db5-82c3-d8a1ee0b4fac
-- title:
--   Cyc Inertial: not le one
-- statement:
--   The Cyc Inertial construction uses the not le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L186-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L186-L206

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

theorem GlobalTheory.CycInertial.not_le_one [CharZero K] (w : Valuation K Γ) {l k : ℕ} [Fact l.Prime] (hw : w (l : K) < 1)
    {z : K} (hz : IsPrimitiveRoot z (l ^ (k + 1))) (u s : Algebra.adjoin ℤ ({z} : Set K))
    (hu : ¬ gen z - 1 ∣ u) (hs : s ≠ 0) : ¬ w ((u : K) / ((z - 1) * s)) ≤ 1 := by sorry
