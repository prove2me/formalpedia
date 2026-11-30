-- Prove2me | Theorems.hex_d8.hex_64.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phib_monic
-- name    : Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_monic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:21:53.300904+00:00
-- url     : https://prove2.me/theorems/d864751d-0bd1-539a-9ea6-bc25a0058868
-- title:
--   Frobenius Span Lemma: phib monic
-- statement:
--   The Frobenius Span Lemma construction uses the phib monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L21-L37

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_4e.hex_05.Thm_Formalism_MainNotions_LiftingTheory_phib_monic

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
variable {O : Type} [CommRing O]

theorem Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_monic [Nontrivial O] (p : ℕ) (hp : p.Prime) :
    (phibY O p).Monic ∧ (phibY O p).natDegree = p := by sorry
