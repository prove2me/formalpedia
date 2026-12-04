-- Prove2me | Theorems.hex_c3.hex_6e.Thm_GlobalTheory_ColPeriod_EntQ_k_le_N
-- name    : GlobalTheory.ColPeriod.EntQ.k_le_N
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:17:19.571247+00:00
-- url     : https://prove2.me/theorems/c36e646a-1f08-5e97-bbf5-4062a9419186
-- title:
--   Ent Q: k le N
-- statement:
--   The Ent Q construction uses the k le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntOfHomAt.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntOfHomAt.lean#L102-L104

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory.GO.ChRoot GlobalTheory.TopStep
open GlobalTheory GlobalTheory.ColPeriod GlobalTheory.ColPeriod.EntQ

theorem GlobalTheory.ColPeriod.EntQ.k_le_N (R : Ranks) (j : ℕ) : R.k ≤ R.N j := by sorry
