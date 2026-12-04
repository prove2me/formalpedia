-- Prove2me | Theorems.hex_5c.hex_1d.Thm_GlobalTheory_PMon_Ram_int_dvd_of_eq_pow_mul
-- name    : GlobalTheory.PMon.Ram.int_dvd_of_eq_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:25.177507+00:00
-- url     : https://prove2.me/theorems/5c1df865-09a1-570f-9e27-a30a3c880572
-- title:
--   Ram: int dvd of eq pow mul
-- statement:
--   The Ram construction uses the int dvd of eq pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegerCoboundaryAdditiveModPrimePow.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegerCoboundaryAdditiveModPrimePow.lean#L10-L35

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegerCoboundaryAdditiveModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.int_dvd_of_eq_pow_mul {R : Type} [CommRing R] [IsDomain R] {p : ℕ} (hp : p.Prime)
    (hu : ¬ IsUnit (p : R)) (h0 : (p : R) ≠ 0) :
    ∀ (r : ℕ) (m : ℤ) (w : R), (m : R) = (p : R) ^ r * w → (p : ℤ) ^ r ∣ m := by sorry
