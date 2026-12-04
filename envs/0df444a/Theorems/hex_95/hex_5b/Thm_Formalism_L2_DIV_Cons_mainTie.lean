-- Prove2me | Theorems.hex_95.hex_5b.Thm_Formalism_L2_DIV_Cons_mainTie
-- name    : Formalism.L2.DIV.Cons.mainTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:46:28.601008+00:00
-- url     : https://prove2.me/theorems/955b3d42-b6a7-5909-aba4-d68a399cc1b3
-- title:
--   Cons: main Tie
-- statement:
--   The Cons construction uses the main Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBNum.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBNum.lean#L15-L23

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_43.hex_96.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBNum
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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

theorem Formalism.L2.DIV.Cons.mainTie (L : SizeData₂ D) (Del h0 : ℕ) (u : D.what₂.Word) :
    (ofRecord D L Del h0).mainT (D.mem u).A.T = L.MAIN u := by sorry
