-- Prove2me | Theorems.hex_a5.hex_a9.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phib_main
-- name    : Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:22:42.179329+00:00
-- url     : https://prove2.me/theorems/a5a91751-b670-5a49-b7c8-7645066a0d3f
-- title:
--   Frobenius Span Lemma: phib main
-- statement:
--   The Frobenius Span Lemma construction uses the phib main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L107-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L107-L153

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_b6.hex_36.Thm_Formalism_MainNotions_LiftingTheory_phib_main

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

theorem Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_main (p : ℕ) (hp : p.Prime) [IsAdicComplete (Ideal.span {((p : ℕ) : O)}) O]
    (φ : PowerSeries O →ₐ[O] PowerSeries O) (hφ : φ PowerSeries.X = (1 + PowerSeries.X) ^ p - 1)
    (a : PowerSeries O) :
    ∃ e : Fin p → PowerSeries O, a = ∑ k : Fin p, PowerSeries.X ^ (k : ℕ) * φ (e k) := by sorry
