-- Prove2me | Theorems.hex_c7.hex_64.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_hsymm
-- name    : Formalism.MainNotions.G.GLWeightTheory.pie_hsymm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:45:02.358212+00:00
-- url     : https://prove2.me/theorems/c7645619-fec3-515b-b446-b62256c14ce4
-- title:
--   GLWeight Theory: pie hsymm
-- statement:
--   The GLWeight Theory construction uses the pie hsymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PieAltApply.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PieAltApply.lean#L13-L23

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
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

theorem Formalism.MainNotions.G.GLWeightTheory.pie_hsymm (n b : ℕ) : hsymm (Fin n) ℤ b =
    ∑ s : Sym (Fin n) b, ∏ i, (X i : MvPolynomial (Fin n) ℤ) ^ pie_cnt s i := by sorry
