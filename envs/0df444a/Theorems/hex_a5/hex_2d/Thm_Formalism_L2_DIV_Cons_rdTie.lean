-- Prove2me | Theorems.hex_a5.hex_2d.Thm_Formalism_L2_DIV_Cons_rdTie
-- name    : Formalism.L2.DIV.Cons.rdTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:46:30.103095+00:00
-- url     : https://prove2.me/theorems/a52dedce-ffe9-57fd-a14f-efb6a1d6d67e
-- title:
--   Cons: rd Tie
-- statement:
--   The Cons construction uses the rd Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBNum.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBNum.lean#L13-L13

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_43.hex_96.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBNum
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}

theorem Formalism.L2.DIV.Cons.rdTie (L : SizeData₂ D) (Del h0 : ℕ) : (ofRecord D L Del h0).rd = D.host.rdE := by sorry
