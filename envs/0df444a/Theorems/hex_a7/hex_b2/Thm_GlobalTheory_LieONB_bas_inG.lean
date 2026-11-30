-- Prove2me | Theorems.hex_a7.hex_b2.Thm_GlobalTheory_LieONB_bas_inG
-- name    : GlobalTheory.LieONB.bas_inG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:51:00.35805+00:00
-- url     : https://prove2.me/theorems/a7b21e95-2c81-53e7-abc4-18995c7ab355
-- title:
--   Lie ONB: bas in G
-- statement:
--   The Lie ONB construction uses the bas in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L73-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L73-L94

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LieONB
variable {n : ℕ}

theorem GlobalTheory.LieONB.bas_inG (ε : Fin n → Bool) (a b : Fin n) : inG ε (bas ε a b) := by sorry
