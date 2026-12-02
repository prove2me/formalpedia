-- Prove2me | Theorems.hex_91.hex_3f.Thm_Formalism_L2_G_Pend_aw_tgt
-- name    : Formalism.L2.G.Pend.aw_tgt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:42:42.29369+00:00
-- url     : https://prove2.me/theorems/913fd802-f517-568c-bd40-0b0ba79a965a
-- title:
--   Pend: aw tgt
-- statement:
--   The Pend construction uses the aw tgt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L256-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L256-L262

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.G.Pend.aw_tgt : ∀ v j (La : X.Lt j) (La' : X.Lt (j + 1))
    (L'' : Submodule ((X.Pj (j + 1)).W (X.vJ (j + 1) v))
      (Fin ((X.Pj (j + 1)).m + 1) → (X.Pj (j + 1)).Qq (X.vJ (j + 1) v))),
    aw X v j La (La'.1, Function.update La'.2 (X.vJ (j + 1) v) L'') = aw X v j La La' := by sorry
