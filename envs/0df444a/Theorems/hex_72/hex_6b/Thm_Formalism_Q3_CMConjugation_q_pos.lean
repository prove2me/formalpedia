-- Prove2me | Theorems.hex_72.hex_6b.Thm_Formalism_Q3_CMConjugation_q_pos
-- name    : Formalism.Q3.CMConjugation.q_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:57:05.203719+00:00
-- url     : https://prove2.me/theorems/726b8579-c0fe-4931-b898-cc389bbfc10b
-- title:
--   CMConjugation: q pos
-- statement:
--   The CMConjugation construction uses the q pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CMTypeGalois/CMTypeFrobenius/HostConj.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CMTypeGalois/CMTypeFrobenius/HostConj.lean#L14-L14

import Mathlib
import Definitions.hex_a0.hex_7a.Def_Formalism_CMTypeGalois_StatementField
import Definitions.hex_57.hex_5f.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.Q3
open Formalism.Q3.CMConjugation
variable {q : Fin 3 → ℕ} {E : Type} [Field E] [NumberField E] {α : Fin 3 → E}

theorem Formalism.Q3.CMConjugation.q_pos (hq : Hyp3 q) (i : Fin 3) : 0 < q i := by sorry
