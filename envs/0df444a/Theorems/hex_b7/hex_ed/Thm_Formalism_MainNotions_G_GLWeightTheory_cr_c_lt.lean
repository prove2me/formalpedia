-- Prove2me | Theorems.hex_b7.hex_ed.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_c_lt
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_c_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:29:44.361504+00:00
-- url     : https://prove2.me/theorems/b7ed21fe-44d4-5e13-b6f1-3394f230fbcd
-- title:
--   GLWeight Theory: cr c lt
-- statement:
--   The GLWeight Theory construction uses the cr c lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L97-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L97-L114

import Definitions.hex_38.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repResIsGLRep
import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.cr_c_lt {lam mu : Fin n → ℤ} (hl : Dominant lam) (hm : Dominant mu) (h : lam - mu ∈ cr_Pos n)
    (hpos : 0 < weightHeight' (lam - mu)) : cr_c mu < cr_c lam := by sorry
