-- Prove2me | Theorems.hex_5c.hex_67.Thm_GlobalTheory_LieIndex_norm_of_map_eq_span
-- name    : GlobalTheory.LieIndex.norm_of_map_eq_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:06:02.139706+00:00
-- url     : https://prove2.me/theorems/5c67b456-a98f-5db6-9554-75f21acca27d
-- title:
--   Lie Index: norm of map eq span
-- statement:
--   The Lie Index construction uses the norm of map eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L305-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L305-L353

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex

theorem GlobalTheory.LieIndex.norm_of_map_eq_span {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {𝔭 : HeightOneSpectrum (𝓞 K)}
    {i : K →+* ℂ_[ℓ]} (he : 0 < Formalism.BasicNotions.vAdd 𝔭 (ℓ : K))
    (hi : ∀ z : K, z ≠ 0 → ‖i z‖ = (ℓ : ℝ) ^ (-((Formalism.BasicNotions.vAdd 𝔭 z : ℝ) / (Formalism.BasicNotions.vAdd 𝔭 (ℓ : K) : ℝ))))
    {j : 𝓞 K →+* 𝓞_ℂ_[ℓ]} (hj : ∀ a, algebraMap 𝓞_ℂ_[ℓ] ℂ_[ℓ] (j a) = i a) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    {d : 𝓞_ℂ_[ℓ]} (h : I.map j = Ideal.span {d}) :
    ‖algebraMap 𝓞_ℂ_[ℓ] ℂ_[ℓ] d‖ =
      (ℓ : ℝ) ^ (-((multiplicity 𝔭.asIdeal I : ℝ) / (Formalism.BasicNotions.vAdd 𝔭 (ℓ : K) : ℝ))) := by sorry
