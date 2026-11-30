-- Prove2me | Theorems.hex_56.hex_30.Thm_GlobalTheory_ArcCM_Room_assemble
-- name    : GlobalTheory.ArcCM.Room.assemble
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:20:17.776912+00:00
-- url     : https://prove2.me/theorems/56302c8a-cace-5863-9b59-7d5464efc675
-- title:
--   Room: assemble
-- statement:
--   The Room construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LogLeSelf.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LogLeSelf.lean#L13-L30

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LogLeSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.Room

theorem GlobalTheory.ArcCM.Room.assemble (K M P z s lc lL lr lR lo ld ln : ℝ) (hz : 1 ≤ z) (hP : z ≤ P) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hs : 1 ≤ s) (hc : lc ≤ K * z) (hL : lL ≤ M * P) (hr : lr ≤ K * z) (hR : lR ≤ z) (ho : lo ≤ K * z)
    (hd : ld ≤ K * z) (hn : ln ≤ M * P) :
    4 * Real.pi + (lc / 2 + lL + lr + lR) * s ≤ (17 + 2 * K + M) * P * s ∧
    ((1 + lo) / 2 + (1 / 2) * lL) * s ≤ (17 + 2 * K + M) * P * s ∧
    ld + ln ≤ (17 + 2 * K + M) * P := by sorry
