-- Prove2me | Theorems.hex_7a.hex_de.Thm_Formalism_MainNotions_UnusedSlot80_CrC_vanish_of_XU
-- name    : Formalism.MainNotions.UnusedSlot80.CrC.vanish_of_XU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:58:46.590513+00:00
-- url     : https://prove2.me/theorems/7ade6f32-af58-555c-a1cb-37320b754ff4
-- title:
--   Cr C: vanish of XU
-- statement:
--   The Cr C construction uses the vanish of XU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VanishOfXU.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VanishOfXU.lean#L56-L62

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

theorem Formalism.MainNotions.UnusedSlot80.CrC.vanish_of_XU {U : PowerSeries LL} (hU : constantCoeff U ≠ 0) {m : ℤ} {F : ℤ → V} (hF : LB m F)
    (H : ℕ) (N : ℤ) (h : ∀ r < N + H, smulS (X ^ H * U) F r = 0) : LB N F := by sorry
