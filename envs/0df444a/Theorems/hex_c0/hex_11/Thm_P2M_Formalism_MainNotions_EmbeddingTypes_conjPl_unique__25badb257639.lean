-- Prove2me | Theorems.hex_c0.hex_11.Thm_P2M_Formalism_MainNotions_EmbeddingTypes_conjPl_unique__25badb257639
-- name    : P2M_Formalism_MainNotions_EmbeddingTypes_conjPl_unique__25badb257639
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:04:59.176258+00:00
-- url     : https://prove2.me/theorems/c011d7b6-eb30-54c1-bb07-fe56bf8568c9
-- title:
--   P2 M Formalism Main Notions Embedding Types conj Pl unique  25badb257639: P2 M Formalism Main Notions Embedding Types conj Pl unique  25badb257639
-- statement:
--   The P2 M Formalism Main Notions Embedding Types conj Pl unique  25badb257639 construction uses the P2 M Formalism Main Notions Embedding Types conj Pl unique  25badb257639 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L405-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L405-L412

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain

theorem P2M_Formalism_MainNotions_EmbeddingTypes_conjPl_unique__25badb257639 {E : Type} [Field E] [NumberField E] (cj : E ≃ₐ[ℚ] E)
    (u u' v : HeightOneSpectrum (𝓞 E))
    (h : ∀ x y : 𝓞 E, (y : E) = cj (x : E) → (x ∈ u.asIdeal ↔ y ∈ v.asIdeal))
    (h' : ∀ x y : 𝓞 E, (y : E) = cj (x : E) → (x ∈ u'.asIdeal ↔ y ∈ v.asIdeal)) : u = u' := by sorry

alias «Formalism».«MainNotions».«EmbeddingTypes».«conjPl_unique'» := P2M_Formalism_MainNotions_EmbeddingTypes_conjPl_unique__25badb257639
