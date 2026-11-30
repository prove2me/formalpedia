-- Prove2me | Theorems.hex_78.hex_88.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phib_div
-- name    : Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_div
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:22:56.985866+00:00
-- url     : https://prove2.me/theorems/788883e8-ed8c-560d-b236-b7111ab57f86
-- title:
--   Frobenius Span Lemma: phib div
-- statement:
--   The Frobenius Span Lemma construction uses the phib div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L51-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L51-L71

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_8a.hex_2a.Thm_Formalism_MainNotions_LiftingTheory_phib_div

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

theorem Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_div (p : ℕ) (hp : p.Prime) [IsAdicComplete (Ideal.span {((p : ℕ) : O)}) O]
    (f : PowerSeries O) : ∃ (q : PowerSeries O) (r : Polynomial O), r.degree < (p : WithBot ℕ) ∧
      f = ((1 + PowerSeries.X) ^ p - 1) * q + (r : PowerSeries O) := by sorry
