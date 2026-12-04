-- Prove2me | Theorems.hex_d1.hex_e6.Thm_RootFieldNumerics_FlImm_dM_mul
-- name    : RootFieldNumerics.FlImm.dM_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:50.622545+00:00
-- url     : https://prove2.me/theorems/d1e6ec01-f1b6-5b77-9920-5c2bbcdc24be
-- title:
--   Fl Imm: d M mul
-- statement:
--   The Fl Imm construction uses the d M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L69-L80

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

theorem RootFieldNumerics.FlImm.dM_mul {f g : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ} {t : Fin e → ℂ}
    (hf : ∀ a b, AnalyticAt ℂ (fun z => f z a b) t) (hg : ∀ a b, AnalyticAt ℂ (fun z => g z a b) t) (v : Fin e → ℂ) :
    dM (fun z => f z * g z) t v = dM f t v * g t + f t * dM g t v := by sorry
