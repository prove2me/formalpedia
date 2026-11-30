-- Prove2me | Theorems.hex_a9.hex_2a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_siegel_div_le_mul
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.siegel_div_le_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:53.415131+00:00
-- url     : https://prove2.me/theorems/a92a9781-e3e5-55a6-8cd1-ae49020c0eb2
-- title:
--   Cuspidal Spectrum: siegel div le mul
-- statement:
--   The Cuspidal Spectrum construction uses the siegel div le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelCount.lean#L38-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelCount.lean#L38-L58

import Mathlib
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.siegel_div_le_mul {t : ℝ} (ht : 0 < t) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hs : ∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) {R : ℝ} (hR1 : 1 ≤ R)
    (hR : ∀ i j : Fin n, i < j → ρ i / ρ j ≤ R) (l m : Fin n) :
    ρ l / ρ m ≤ (max 1 t⁻¹) ^ n * R := by sorry
