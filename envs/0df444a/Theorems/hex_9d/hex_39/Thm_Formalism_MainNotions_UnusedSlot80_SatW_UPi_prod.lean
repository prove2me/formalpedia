-- Prove2me | Theorems.hex_9d.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_prod
-- name    : Formalism.MainNotions.UnusedSlot80.SatW.UPi.prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:15:50.865884+00:00
-- url     : https://prove2.me/theorems/9d3911b2-8bf5-482d-b476-a6833e10a6c5
-- title:
--   UPi: prod
-- statement:
--   The UPi construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L42-L44

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] {n : ℕ}

theorem Formalism.MainNotions.UnusedSlot80.SatW.UPi.prod {p : ℕ} {ι : Type} (s : Finset ι) (g : ι → LetA O n) (hg : ∀ i ∈ s, UPi p (g i)) :
    UPi p (∏ i ∈ s, g i) := by sorry
