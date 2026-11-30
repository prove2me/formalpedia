-- Prove2me | Theorems.hex_78.hex_eb.Thm_GlobalTheory_GaugeEx_FibExist_isOpen_isUnit
-- name    : GlobalTheory.GaugeEx.FibExist.isOpen_isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:54:19.859683+00:00
-- url     : https://prove2.me/theorems/78eb10e8-f3aa-5b34-9d7b-8943f2c2e0c1
-- title:
--   Fib Exist: is Open is Unit
-- statement:
--   The Fib Exist construction uses the is Open is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L28-L29

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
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
omit [IsTopologicalRing R]

theorem GlobalTheory.GaugeEx.FibExist.isOpen_isUnit (h : IsOpenUnits R) : IsOpen {a : R | IsUnit a} := by sorry
