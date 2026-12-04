-- Prove2me | Theorems.hex_69.hex_d7.Thm_GlobalTheory_RayMaximal_range_le
-- name    : GlobalTheory.RayMaximal.range_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:10:09.329128+00:00
-- url     : https://prove2.me/theorems/69d7dd81-f4c0-5a00-8255-b8efdafa7161
-- title:
--   Ray Maximal: range le
-- statement:
--   The Ray Maximal construction uses the range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/NonemptyAlgHomOfIsRayOfDvd.lean#L141-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/NonemptyAlgHomOfIsRayOfDvd.lean#L141-L198

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofinite
import Definitions.hex_ac.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobenius
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTop
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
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
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.RayMaximal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.RayMaximal.range_le {L L' M : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    [Field L'] [NumberField L'] [Algebra K L'] [IsAbelianGalois K L'] [Field M] [NumberField M] [Algebra K M]
    [IsGalois K M] [Algebra L M] [IsScalarTower K L M] [Algebra L' M] [IsScalarTower K L' M] {𝔪 : Ideal (𝓞 K)}
    (hM : Subgroup.closure {σ : M ≃ₐ[K] M | ∃ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔪 ∧ IsFrob M 𝔭 σ} = ⊤)
    (h : IsRay L 𝔪) (h' : ∀ χ : (L' ≃ₐ[K] L') →* ℂˣ, IsModulus L' χ 𝔪) :
    (IsScalarTower.toAlgHom K L' M).fieldRange ≤ (IsScalarTower.toAlgHom K L M).fieldRange := by sorry
