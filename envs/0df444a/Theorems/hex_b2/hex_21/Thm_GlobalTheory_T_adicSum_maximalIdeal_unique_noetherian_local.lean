-- Prove2me | Theorems.hex_b2.hex_21.Thm_GlobalTheory_T_adicSum_maximalIdeal_unique_noetherian_local
-- name    : GlobalTheory.T.adicSum_maximalIdeal_unique_noetherian_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:25:31.621729+00:00
-- url     : https://prove2.me/theorems/b221c4bc-2267-54ce-a63c-fddadcb4b966
-- title:
--   T: adic Sum maximal Ideal unique noetherian local
-- statement:
--   The T construction uses the adic Sum maximal Ideal unique noetherian local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicSumMaximalIdealUniqueNoetherianLocalStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicSumMaximalIdealUniqueNoetherianLocalStatement.lean#L6-L7

import Mathlib
import Definitions.hex_df.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicSumMaximalIdealUniqueNoetherianLocal
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_80.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicSumMaximalIdealUniqueNoetherianLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.UT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adicSum_maximalIdeal_unique_noetherian_local : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (Ix : Type) (x : Ix → R) (s s' : R), SumI (maximalIdeal R) x s → SumI (maximalIdeal R) x s' → s = s' := by sorry
