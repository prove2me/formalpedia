-- Prove2me | Theorems.hex_af.hex_cf.Thm_Formalism_MainNotions_Gaps_Loc_fr_lat_of
-- name    : Formalism.MainNotions.Gaps.Loc.fr_lat_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:30:28.742143+00:00
-- url     : https://prove2.me/theorems/afcf68ce-1b7a-57d9-bb1d-27aa05763e38
-- title:
--   Loc: fr lat of
-- statement:
--   The Loc construction uses the fr lat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocIdFr.lean#L55-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocIdFr.lean#L55-L147

import Definitions.hex_ae.hex_d1.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CompletionIntegersIff
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.Loc
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.MainNotions.Gaps.Loc.fr_lat_of {k : ℕ} (w : HeightOneSpectrum (𝓞 F))
    (φ : E ⊗[F] w.adicCompletion F ≃+* w.adicCompletion F × w.adicCompletion F)
    (halg : ∀ a : w.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))
    (Λ : Submodule (𝓞 E) (Fin k → E)) (B : GL (Fin k) E)
    (h1 : ∀ x ∈ Λ, ∀ a, (((B⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) *ᵥ x) a ∈ (algebraMap (𝓞 E) E).range)
    (N : ℕ) (hN : (N : 𝓞 F) ∉ w.asIdeal)
    (h2 : ∀ i, (N : E) • ((B : Matrix (Fin k) (Fin k) E) *ᵥ Pi.single i 1) ∈ Λ)
    (t : Fin k → w.adicCompletion F) :
    (∃ x ∈ Formalism.L2.Herm.locL w Λ, ∀ a, (φ (x a)).1 = t a) ↔
      ∀ a, (((bc (((RingHom.fst _ _).comp φ.toRingHom).comp (inclE (F := F) (w.adicCompletion F))) B)⁻¹ :
        GL (Fin k) (w.adicCompletion F)) : Matrix (Fin k) (Fin k) (w.adicCompletion F)).mulVec t a ∈
          w.adicCompletionIntegers F := by sorry
