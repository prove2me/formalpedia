-- Prove2me | Theorems.hex_6f.hex_72.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_latAt_succ_upd
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.latAt_succ_upd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:32:12.917514+00:00
-- url     : https://prove2.me/theorems/6f724709-6bd1-4b4a-aa87-bad5d026a41e
-- title:
--   Pf: lat At succ upd
-- statement:
--   The Pf construction uses the lat At succ upd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LatAtZeroUpd.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LatAtZeroUpd.lean#L17-L21

import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_dc.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LatAtZeroUpd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.latAt_succ_upd (v : X.Pl) (j : ℕ) (L' : (X.Pj (j + 1)).Tup)
    (L1 : Submodule ((X.Pj (j + 1)).W (X.vJ (j + 1) v)) (Fin ((X.Pj (j + 1)).m + 1) → (X.Pj (j + 1)).Qq (X.vJ (j + 1) v))) :
    X.latAt v (j + 1) (Function.update L' (X.vJ (j + 1) v) L1) = L1 := by sorry
