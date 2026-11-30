-- Prove2me | Theorems.hex_5f.hex_4c.Thm_Formalism_MainNotions_UnusedSlot80_CrC_LB_fsum
-- name    : Formalism.MainNotions.UnusedSlot80.CrC.LB_fsum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:59:01.608524+00:00
-- url     : https://prove2.me/theorems/5f4c2ee9-e797-5d25-af3f-44933d706987
-- title:
--   Cr C: LB fsum
-- statement:
--   The Cr C construction uses the LB fsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VanishOfXU.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VanishOfXU.lean#L32-L37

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

theorem Formalism.MainNotions.UnusedSlot80.CrC.LB_fsum {ι : Type} (s : Finset ι) {m : ℤ} (F : ι → ℤ → V) (hF : ∀ i, LB m (F i)) :
    LB m (∑ i ∈ s, F i) := by sorry
