-- Prove2me | Theorems.hex_96.hex_18.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_LB_smulS_X
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.Tools.LB_smulS_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:17.289478+00:00
-- url     : https://prove2.me/theorems/96187cc9-d00e-58a5-80cb-1106b9dbf5bc
-- title:
--   Tools: LB smul S X
-- statement:
--   The Tools construction uses the LB smul S X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowerCongruenceOfAdmitted.lean#L286-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowerCongruenceOfAdmitted.lean#L286-L290

import Mathlib
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.CrystallineLiftingInputs.Tools.LB_smulS_X {m : ℤ} {f : ℤ → V} (hf : LB m f) (e : ℕ) (g : PowerSeries LL) :
    LB (m + e) (smulS (PowerSeries.X ^ e * g) f) := by sorry
