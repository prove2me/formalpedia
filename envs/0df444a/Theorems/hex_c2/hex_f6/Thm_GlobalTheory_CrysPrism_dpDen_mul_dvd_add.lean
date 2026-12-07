-- Prove2me | Theorems.hex_c2.hex_f6.Thm_GlobalTheory_CrysPrism_dpDen_mul_dvd_add
-- name    : GlobalTheory.CrysPrism.dpDen_mul_dvd_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:06.791482+00:00
-- url     : https://prove2.me/theorems/c2f68080-7b1a-5d92-ba78-c9b2fd807077
-- title:
--   Crys Prism: dp Den mul dvd add
-- statement:
--   The Crys Prism construction uses the dp Den mul dvd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulMemCrystallinePrismDividedPowerFamilies.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulMemCrystallinePrismDividedPowerFamilies.lean#L10-L18

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_da.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulMemCrystallinePrismDividedPowerFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism

theorem GlobalTheory.CrysPrism.dpDen_mul_dvd_add (e i₁ i₂ n₁ n₂ : ℕ) :
    dpDen e i₁ n₁ * dpDen e i₂ n₂ ∣ dpDen e (i₁ + i₂) (n₁ + n₂) := by sorry
