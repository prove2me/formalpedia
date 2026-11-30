-- Prove2me | Theorems.hex_5f.hex_91.Thm_Formalism_MainNotions_G_GLWeightTheory_letter_weight_eq_multidegree
-- name    : Formalism.MainNotions.G.GLWeightTheory.letter_weight_eq_multidegree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:31:42.200216+00:00
-- url     : https://prove2.me/theorems/5f914d20-2e3a-5b6d-921d-3261f60d43ab
-- title:
--   GLWeight Theory: letter weight eq multidegree
-- statement:
--   The GLWeight Theory construction uses the letter weight eq multidegree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L86-L90

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.letter_weight_eq_multidegree {ι : Type} [Fintype ι] {r : ℕ} (i : ι) (m : ι × Fin r →₀ ℕ) :
    Finsupp.weight (letterDegreeWeight i) m = multideg m i := by sorry
