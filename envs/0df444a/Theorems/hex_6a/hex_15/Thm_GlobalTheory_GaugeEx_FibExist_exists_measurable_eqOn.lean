-- Prove2me | Theorems.hex_6a.hex_15.Thm_GlobalTheory_GaugeEx_FibExist_exists_measurable_eqOn
-- name    : GlobalTheory.GaugeEx.FibExist.exists_measurable_eqOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:54:26.610131+00:00
-- url     : https://prove2.me/theorems/6a158a35-fa6a-57a5-bb9c-45f49e563a15
-- title:
--   Fib Exist: exists measurable eq On
-- statement:
--   The Fib Exist construction uses the exists measurable eq On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L42-L49

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.FibExist
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.GaugeEx.FibExist.exists_measurable_eqOn {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (y : Y) {U : Set X} (hU : IsOpen U)
    {f : X → Y} (hf : ContinuousOn f U) :
    ∃ g : X → Y, Measurable g ∧ (∀ x ∈ U, g x = f x) ∧ ∀ x ∉ U, g x = y := by sorry
