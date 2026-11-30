-- Prove2me | Theorems.hex_d3.hex_8c.Thm_Formalism_MainNotions_UnusedSlot80_CrC_smulS_shift
-- name    : Formalism.MainNotions.UnusedSlot80.CrC.smulS_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:58:47.491845+00:00
-- url     : https://prove2.me/theorems/d38c6aa0-5db2-5091-8ec3-de1c34bd61cc
-- title:
--   Cr C: smul S shift
-- statement:
--   The Cr C construction uses the smul S shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VanishOfXU.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VanishOfXU.lean#L47-L49

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_ae.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoeffAlgMul
import Definitions.hex_62.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_VanishOfXU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrC
open Formalism.MainNotions.N.Pv.LocalLengthBound.Ser PowerSeries
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.UnusedSlot80.CrC.smulS_shift (g : PowerSeries LL) {m : ℤ} {F : ℤ → V} (hF : LB m F) (H : ℕ) :
    smulS (X ^ H * g) F = fun r => smulS g F (r - H) := by sorry
