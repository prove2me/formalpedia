-- Prove2me | Theorems.hex_d0.hex_d3.Thm_RootFieldNumerics_FlImm_an_mul
-- name    : RootFieldNumerics.FlImm.an_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:22:44.974405+00:00
-- url     : https://prove2.me/theorems/d0d3d243-4d68-56c0-9f97-0baaba32a431
-- title:
--   Fl Imm: an mul
-- statement:
--   The Fl Imm construction uses the an mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L48-L52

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

theorem RootFieldNumerics.FlImm.an_mul {f g : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ} {t : Fin e → ℂ}
    (hf : ∀ a b, AnalyticAt ℂ (fun z => f z a b) t) (hg : ∀ a b, AnalyticAt ℂ (fun z => g z a b) t) (a b : Fin N) :
    AnalyticAt ℂ (fun z => (f z * g z) a b) t := by sorry
