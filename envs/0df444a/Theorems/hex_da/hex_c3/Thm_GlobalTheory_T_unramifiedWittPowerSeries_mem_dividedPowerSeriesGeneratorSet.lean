-- Prove2me | Theorems.hex_da.hex_c3.Thm_GlobalTheory_T_unramifiedWittPowerSeries_mem_dividedPowerSeriesGeneratorSet
-- name    : GlobalTheory.T.unramifiedWittPowerSeries_mem_dividedPowerSeriesGeneratorSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:22:27.152758+00:00
-- url     : https://prove2.me/theorems/dac3ef28-bc3c-50ce-833b-c7e80bab8666
-- title:
--   T: unramified Witt Power Series mem divided Power Series Generator Set
-- statement:
--   The T construction uses the unramified Witt Power Series mem divided Power Series Generator Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedWittPowerSeriesMemDividedPowerSeriesGeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedWittPowerSeriesMemDividedPowerSeriesGeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittPowerSeriesMemDividedPowerSeriesGe
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_04.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittPowerSeriesMemDividedPowerSeriesGeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramifiedWittPowerSeries_mem_dividedPowerSeriesGeneratorSet : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ x : (Wq l a)⟦X⟧, inclS t K x ∈ SdSet t K e := by sorry
