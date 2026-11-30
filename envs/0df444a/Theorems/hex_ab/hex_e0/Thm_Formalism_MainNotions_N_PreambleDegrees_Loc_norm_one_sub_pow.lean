-- Prove2me | Theorems.hex_ab.hex_e0.Thm_Formalism_MainNotions_N_PreambleDegrees_Loc_norm_one_sub_pow
-- name    : Formalism.MainNotions.N.PreambleDegrees.Loc.norm_one_sub_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T10:03:52.329781+00:00
-- url     : https://prove2.me/theorems/abe043f6-7dab-40cb-8b25-a6dfb9a16299
-- title:
--   Loc: norm one sub pow
-- statement:
--   The Loc construction uses the norm one sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ProdOneSubPrimitiveRoots.lean#L151-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ProdOneSubPrimitiveRoots.lean#L151-L158

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PreambleDegrees Formalism.MainNotions.N.PreambleDegrees.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Polynomial
variable {l : ℕ} [Fact l.Prime]
variable (l)
variable {l}

theorem Formalism.MainNotions.N.PreambleDegrees.Loc.norm_one_sub_pow {k : ℕ} (hk : 0 < k) {z : Om l} (hz : IsPrimitiveRoot z (l ^ k)) :
    ‖1 - z‖ ^ (l ^ k).totient = (l : ℝ)⁻¹ := by sorry
