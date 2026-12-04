-- Prove2me | Theorems.hex_da.hex_9d.Thm_GlobalTheory_InertUnitNorm_exists_approx_mod
-- name    : GlobalTheory.InertUnitNorm.exists_approx_mod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:33:56.040531+00:00
-- url     : https://prove2.me/theorems/da9d8f14-1c43-5229-9142-f37523a647d3
-- title:
--   Inert Unit Norm: exists approx mod
-- statement:
--   The Inert Unit Norm construction uses the exists approx mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitEqNormCompletionTensorOfIsInertAt.lean#L124-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitEqNormCompletionTensorOfIsInertAt.lean#L124-L175

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.InertUnitNorm
open IsDedekindDomain.HeightOneSpectrum Polynomial

theorem GlobalTheory.InertUnitNorm.exists_approx_mod {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (b c u₀ : 𝓞 F) (h2 : (2 : 𝓞 F) ∉ v.asIdeal) (hroot : ∀ r : 𝓞 F, r ^ 2 + b * r + c ∉ v.asIdeal)
    (hu : u₀ ∉ v.asIdeal) :
    ∃ r s : 𝓞 F, r ^ 2 - b * r * s + c * s ^ 2 - u₀ ∈ v.asIdeal ∧
      (2 * r - b * s ∉ v.asIdeal ∨ 2 * c * s - b * r ∉ v.asIdeal) := by sorry
