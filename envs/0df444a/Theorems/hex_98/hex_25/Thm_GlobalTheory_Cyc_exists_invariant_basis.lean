-- Prove2me | Theorems.hex_98.hex_25.Thm_GlobalTheory_Cyc_exists_invariant_basis
-- name    : GlobalTheory.Cyc.exists_invariant_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:50:17.208325+00:00
-- url     : https://prove2.me/theorems/9825fb17-5500-5540-be7d-6fef4c3c7a1c
-- title:
--   Cyc: exists invariant basis
-- statement:
--   The Cyc construction uses the exists invariant basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L252-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L252-L292

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc
open InvBasis

theorem GlobalTheory.Cyc.exists_invariant_basis : ∀ (l : ℕ) [Fact l.Prime], ∀ (LL : FinExt l) (s r : ℕ) (u : ℤ_[l]ˣ), 1 ≤ s → (l = 2 → 2 ≤ s) → ‖(u : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ)) → ∀ G : Matrix (Fin r) (Fin r) (PowerSeries ↥(OL LL)), G.map PowerSeries.constantCoeff = 1 → ∃ U V : Matrix (Fin r) (Fin r) (PowerSeries ↥LL.1), U * V = 1 ∧ U.map PowerSeries.constantCoeff = 1 ∧ G.map (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1)) * U.map (act l ↥LL.1 u) = U ∧ (∀ c : Fin r → PowerSeries ↥LL.1, (G.map (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1))).mulVec (fun i => act l ↥LL.1 u (c i)) = c → c = U.mulVec fun i => PowerSeries.C (PowerSeries.constantCoeff (c i))) ∧ ∀ i j, (∀ r : ℝ, 0 < r → r < (l : ℝ) ^ (-((s : ℝ) + 1 / ((l : ℝ) - 1))) → Filter.Tendsto (fun k : ℕ => ‖((PowerSeries.coeff k (U i j) : ↥LL.1) : Om l)‖ * r ^ k) Filter.atTop (nhds 0)) ∧ (∀ r : ℝ, 0 < r → r < (l : ℝ) ^ (-((s : ℝ) + 1 / ((l : ℝ) - 1))) → Filter.Tendsto (fun k : ℕ => ‖((PowerSeries.coeff k (V i j) : ↥LL.1) : Om l)‖ * r ^ k) Filter.atTop (nhds 0)) := by sorry
