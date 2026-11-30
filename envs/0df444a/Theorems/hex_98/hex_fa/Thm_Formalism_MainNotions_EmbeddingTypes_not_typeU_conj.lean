-- Prove2me | Theorems.hex_98.hex_fa.Thm_Formalism_MainNotions_EmbeddingTypes_not_typeU_conj
-- name    : Formalism.MainNotions.EmbeddingTypes.not_typeU_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:59:01.804903+00:00
-- url     : https://prove2.me/theorems/98fa55b5-fbb5-519d-95fc-6c064104e3b1
-- title:
--   Embedding Types: not type U conj
-- statement:
--   The Embedding Types construction uses the not type U conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L373-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L373-L389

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

theorem Formalism.MainNotions.EmbeddingTypes.not_typeU_conj {E Lc Kf : Type} [Field E] [Field Lc] [Field Kf] (cj : E →+* E) (b : E) (z : ℂ)
    (hz : z ≠ 0) (hzi : starRingEnd ℂ z = -z)
    (hcj : ∀ (φ : E →+* ℂ) (x : E), φ (cj x) = starRingEnd ℂ (φ x))
    (embK : Lc →+* Kf) (embC : Lc →+* ℂ) (σ : E →+* Kf)
    (h1 : (∀ x, ∃ y, embK y = σ x) ∧ ∃ φ : E →+* ℂ, φ b = z ∧ ∀ x y, embK y = σ x → embC y = φ x)
    (h2 : ∃ φ : E →+* ℂ, φ b = z ∧ ∀ x y, embK y = σ (cj x) → embC y = φ x) : False := by sorry
