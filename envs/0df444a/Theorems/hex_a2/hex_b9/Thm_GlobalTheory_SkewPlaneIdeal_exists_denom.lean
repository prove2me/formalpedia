-- Prove2me | Theorems.hex_a2.hex_b9.Thm_GlobalTheory_SkewPlaneIdeal_exists_denom
-- name    : GlobalTheory.SkewPlaneIdeal.exists_denom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:05:05.708489+00:00
-- url     : https://prove2.me/theorems/a2b94e02-40fc-5e96-a67c-bce88a883ae4
-- title:
--   Skew Plane Ideal: exists denom
-- statement:
--   The Skew Plane Ideal construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprime.lean#L52-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprime.lean#L52-L65

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_b3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTraceStatement
import Definitions.hex_09.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDenominatorIntegralStatement
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprime
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_AdLat_OpenLat_exists_denom
import Theorems.hex_32.hex_e5.Thm_GlobalTheory_CompletedLatticeFinite_exists_denom
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SkewPlaneIdeal

theorem GlobalTheory.SkewPlaneIdeal.exists_denom : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)),
    L.FG → ∀ c : Fin n → E, ∃ d : 𝓞 E, d ≠ 0 ∧ ∀ z ∈ L, IsIntegral ℤ ((d : E) * (z ⬝ᵥ c)) := by sorry
