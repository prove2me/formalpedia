-- Prove2me | Theorems.hex_ba.hex_7c.Thm_Formalism_MainNotions_LemmaBAlt_right_wedge_eq_total
-- name    : Formalism.MainNotions.LemmaBAlt.right_wedge_eq_total
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:17:38.525945+00:00
-- url     : https://prove2.me/theorems/ba7c0c14-3ecd-5674-b278-bfce26ec39ed
-- title:
--   Lemma BAlt: right wedge eq total
-- statement:
--   The Lemma BAlt construction uses the right wedge eq total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L859-L860
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L859-L860

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)

theorem Formalism.MainNotions.LemmaBAlt.right_wedge_eq_total (x : Fin n → Q) (K : Finset (Fin n) → Q) : wedgeR x K = totalWedge x K := by sorry
