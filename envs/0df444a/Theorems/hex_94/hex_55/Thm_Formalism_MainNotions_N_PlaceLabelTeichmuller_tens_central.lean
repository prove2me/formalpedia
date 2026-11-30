-- Prove2me | Theorems.hex_94.hex_55.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_tens_central
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.tens_central
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:15:57.175119+00:00
-- url     : https://prove2.me/theorems/9455345c-c156-4840-ae5e-d71c38adac25
-- title:
--   Place Label Teichmuller: tens central
-- statement:
--   The Place Label Teichmuller construction uses the tens central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L150-L155

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.tens_central (a : ∀ i, MonoidAlgebra ℂ (G i)) (h : ∀ i x, a i * x = x * a i)
    (x : MonoidAlgebra ℂ (∀ i, G i)) : tens a * x = x * tens a := by sorry
