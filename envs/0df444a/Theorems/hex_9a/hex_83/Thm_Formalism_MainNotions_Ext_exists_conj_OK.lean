-- Prove2me | Theorems.hex_9a.hex_83.Thm_Formalism_MainNotions_Ext_exists_conj_OK
-- name    : Formalism.MainNotions.Ext.exists_conj_OK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:20:07.270523+00:00
-- url     : https://prove2.me/theorems/9a834b39-b2e8-534f-8f74-8c12025b9d60
-- title:
--   Ext: exists conj OK
-- statement:
--   The Ext construction uses the exists conj OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/TestVectorMemSchwartzBruhat.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/TestVectorMemSchwartzBruhat.lean#L11-L28

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_00.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyLogGammaSmallHolds
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric NumberField
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem Formalism.MainNotions.Ext.exists_conj_OK (a : 𝓞 D.host.K) : ∃ a' : 𝓞 D.host.K, (((a' : D.host.K)) : D.host.E) = D.host.conj ((a : D.host.K) : D.host.E) := by sorry
