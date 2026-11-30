-- Prove2me | Theorems.hex_5f.hex_7a.Thm_Formalism_MainNotions_N_LocalShareBounds_sum_wtOf_le_one
-- name    : Formalism.MainNotions.N.LocalShareBounds.sum_wtOf_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:57:40.045053+00:00
-- url     : https://prove2.me/theorems/5f7a9a67-9448-5f8c-80cc-6e0eca389381
-- title:
--   Local Share Bounds: sum wt Of le one
-- statement:
--   The Local Share Bounds construction uses the sum wt Of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalShareBounds.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalShareBounds.lean#L18-L32

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable {D : D7}

theorem Formalism.MainNotions.N.LocalShareBounds.sum_wtOf_le_one (k : Fin 2) (a : MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g k))))
    (S0 : Finset (ZMod (D.host.g k))[X]) (hS0 : ∑ f ∈ S0, D.ntypes.eSer k f = 1) :
    ∑ f ∈ S0, wtOf D k a f ≤ 1 := by sorry
