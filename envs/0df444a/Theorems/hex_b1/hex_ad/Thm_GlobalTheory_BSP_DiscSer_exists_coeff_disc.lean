-- Prove2me | Theorems.hex_b1.hex_ad.Thm_GlobalTheory_BSP_DiscSer_exists_coeff_disc
-- name    : GlobalTheory.BSP.DiscSer.exists_coeff_disc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:21:49.652694+00:00
-- url     : https://prove2.me/theorems/b1ad4bf1-c86d-50ce-9931-1213a869e7f4
-- title:
--   Disc Ser: exists coeff disc
-- statement:
--   The Disc Ser construction uses the exists coeff disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaussNormCoeffWittDisc.lean#L171-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaussNormCoeffWittDisc.lean#L171-L233

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormCoeffWittDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscSer
variable (l : ℕ) {W : Type} [CommRing W] (ρ : ℝ≥0)

theorem GlobalTheory.BSP.DiscSer.exists_coeff_disc : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), 0 < ρ → ρ < 1 →
    ∃ a : ℕ → (bk.DS ρ →+ Disc l (0 : Wq l bk.a) 1),
      (∀ n x, a n (toDisc l (X : bk.S) ρ x) = toDisc l (0 : Wq l bk.a) 1 (coeff n x)) ∧
      (∀ n y, ‖a n y‖ * (ρ : ℝ) ^ n ≤ ‖y‖) ∧
      (∀ y (r : ℝ), 0 ≤ r → (∀ n, ‖a n y‖ * (ρ : ℝ) ^ n ≤ r) → ‖y‖ ≤ r) ∧
      ∀ y, Filter.Tendsto (fun n => ‖a n y‖ * (ρ : ℝ) ^ n) Filter.atTop (nhds 0) := by sorry
