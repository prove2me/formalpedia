-- Prove2me | Theorems.hex_76.hex_28.Thm_GlobalTheory_CrysPrism_fact_div_dvd
-- name    : GlobalTheory.CrysPrism.fact_div_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:28.604209+00:00
-- url     : https://prove2.me/theorems/762806b7-d54f-5db6-ab09-f231f65a4ba9
-- title:
--   Crys Prism: fact div dvd
-- statement:
--   The Crys Prism construction uses the fact div dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedPowerSeriesSubringEqGeneratorSet.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedPowerSeriesSubringEqGeneratorSet.lean#L42-L44

import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_73.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerSeriesSubringEqGeneratorSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysPrism
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (t : Wq l a →ₐ[ℤ_[l]] O) (e : ℕ)

theorem GlobalTheory.CrysPrism.fact_div_dvd (e i j : ℕ) : (i / e).factorial * (j / e).factorial ∣ ((i + j) / e).factorial := by sorry
