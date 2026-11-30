-- Prove2me | Theorems.hex_96.hex_1b.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phib_shift
-- name    : Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:22:43.622133+00:00
-- url     : https://prove2.me/theorems/961b38e2-37a0-5a9d-a705-842ad87d79cf
-- title:
--   Frobenius Span Lemma: phib shift
-- statement:
--   The Frobenius Span Lemma construction uses the phib shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L78-L91

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_27.hex_60.Thm_Formalism_MainNotions_LiftingTheory_phib_shift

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

theorem Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_shift (φ : PowerSeries O →ₐ[O] PowerSeries O) (c : ℕ → O) :
    φ (PowerSeries.mk c) =
      PowerSeries.C (c 0) + φ PowerSeries.X * φ (PowerSeries.mk fun j => c (j + 1)) := by sorry
