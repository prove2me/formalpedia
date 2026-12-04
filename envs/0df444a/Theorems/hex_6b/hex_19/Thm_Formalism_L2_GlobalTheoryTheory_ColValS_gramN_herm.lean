-- Prove2me | Theorems.hex_6b.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_gramN_herm
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.gramN_herm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:13:09.918887+00:00
-- url     : https://prove2.me/theorems/6b19a38e-8d57-5785-83bf-243ed7b47da5
-- title:
--   Col Val S: gram N herm
-- statement:
--   The Col Val S construction uses the gram N herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/SigDEqStar.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/SigDEqStar.lean#L57-L69

import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_e1.hex_b4.Def_Formalism_LocalToGlobal_GlobalTheory_SigDEqStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.ColValS.gramN_herm : (gramN D 0 (Nat.zero_le _))ᴴ = gramN D 0 (Nat.zero_le _) := by sorry
