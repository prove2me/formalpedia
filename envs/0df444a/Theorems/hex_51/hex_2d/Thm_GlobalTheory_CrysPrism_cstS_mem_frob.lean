-- Prove2me | Theorems.hex_51.hex_2d.Thm_GlobalTheory_CrysPrism_cstS_mem_frob
-- name    : GlobalTheory.CrysPrism.cstS_mem_frob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:28:26.097134+00:00
-- url     : https://prove2.me/theorems/512dab48-3de5-5f2b-8a21-9f297230d799
-- title:
--   Crys Prism: cst S mem frob
-- statement:
--   The Crys Prism construction uses the cst S mem frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobSdCongr.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobSdCongr.lean#L16-L30

import Mathlib
import Definitions.hex_4e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CstSApply
import Definitions.hex_45.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMapsDividedPowerSeriesGeneratorSetStatement
import Definitions.hex_d5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTiltFrobeniusEqPowAddMulStatement
import Definitions.hex_0d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerMonomialFrobeniusCongrPowStatement
import Definitions.hex_ab.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerSeriesGeneratorSetEqSumAddMulStatement
import Definitions.hex_73.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerSeriesSubringEqGeneratorSet
import Definitions.hex_86.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSdCongr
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

theorem GlobalTheory.CrysPrism.cstS_mem_frob : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ w : Wq l a, cstS t K w ∈ SdSet t K e ∧ frobTot K a l (cstS t K w) = cstS t K (sigma l a w) := by sorry
