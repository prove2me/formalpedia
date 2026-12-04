-- Prove2me | Theorems.hex_96.hex_99.Thm_GlobalTheory_Published_nonempty_algHom_of_isRay_of_dvd
-- name    : GlobalTheory.Published.nonempty_algHom_of_isRay_of_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:10:27.399704+00:00
-- url     : https://prove2.me/theorems/9699ea25-078b-506e-8f5c-cc056590e588
-- title:
--   Published: nonempty alg Hom of is Ray of dvd
-- statement:
--   The Published construction uses the nonempty alg Hom of is Ray of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/NonemptyAlgHomOfIsRayOfDvd.lean#L227-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/NonemptyAlgHomOfIsRayOfDvd.lean#L227-L231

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
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.nonempty_algHom_of_isRay_of_dvd {K L L' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L] [Field L'] [NumberField L'] [Algebra K L']
    [IsAbelianGalois K L'] {𝔪 𝔫 : Ideal (𝓞 K)} (hn : 𝔫 ≠ ⊥) (hd : 𝔪 ∣ 𝔫) (h : IsRay L 𝔫) (h' : IsRay L' 𝔪) :
    Nonempty (L' →ₐ[K] L) := by sorry
