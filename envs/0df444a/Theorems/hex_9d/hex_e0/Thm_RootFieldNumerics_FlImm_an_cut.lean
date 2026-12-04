-- Prove2me | Theorems.hex_9d.hex_e0.Thm_RootFieldNumerics_FlImm_an_cut
-- name    : RootFieldNumerics.FlImm.an_cut
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:44:50.875045+00:00
-- url     : https://prove2.me/theorems/9de064b9-fbab-58a4-9078-d089804ac1db
-- title:
--   Fl Imm: an cut
-- statement:
--   The Fl Imm construction uses the an cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L54-L58

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_62.hex_95.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqZeroOfTri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Filter Topology Matrix
open RootFieldNumerics.FlImm
variable {N e : ℕ}

theorem RootFieldNumerics.FlImm.an_cut {f : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ} {t : Fin e → ℂ}
    (hf : ∀ a b, AnalyticAt ℂ (fun z => f z a b) t) (b a c : Fin N) : AnalyticAt ℂ (fun z => cutRows (f z) b a c) t := by sorry
