-- Prove2me | Theorems.hex_51.hex_9b.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phib_smodeq
-- name    : Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_smodeq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:38.86417+00:00
-- url     : https://prove2.me/theorems/519b49a3-e54b-54bf-9080-600abb576359
-- title:
--   Frobenius Span Lemma: phib smodeq
-- statement:
--   The Frobenius Span Lemma construction uses the phib smodeq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L183-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L183-L186

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_04.hex_28.Thm_Formalism_MainNotions_LiftingTheory_phib_smodeq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory

theorem Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_smodeq {M : Type} [CommRing M] (c x y : M) (k : ℕ) :
    x ≡ y [SMOD ((Ideal.span {c}) ^ k • ⊤ : Submodule M M)] ↔ c ^ k ∣ x - y := by sorry
