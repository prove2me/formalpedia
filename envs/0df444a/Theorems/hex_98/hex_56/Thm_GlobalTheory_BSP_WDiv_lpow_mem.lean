-- Prove2me | Theorems.hex_98.hex_56.Thm_GlobalTheory_BSP_WDiv_lpow_mem
-- name    : GlobalTheory.BSP.WDiv.lpow_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T21:00:03.7128+00:00
-- url     : https://prove2.me/theorems/9856f39f-6e93-5db0-a78f-7b5f983a91da
-- title:
--   WDiv: lpow mem
-- statement:
--   The WDiv construction uses the lpow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassDivisionClosedDiscBreuilKisin.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassDivisionClosedDiscBreuilKisin.lean#L38-L42

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOnePropertiesStatement
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDiv
variable (l : ℕ) {R : Type} [CommRing R] (ρ : ℝ≥0) (E : R⟦X⟧) (e : ℕ)
variable {l ρ E e}

theorem GlobalTheory.BSP.WDiv.lpow_mem (hl : 0 < l) {A : Type} [CommRing A] (u : A) (σ : ℝ≥0) (a c : ℕ) :
    algebraMap A (PreDisc l u σ) ((l : A) ^ a) * IsLocalization.Away.invSelf (l : A) ^ c ∈
      ball l u σ ((l : ℝ) ^ c / (l : ℝ) ^ a) := by sorry
