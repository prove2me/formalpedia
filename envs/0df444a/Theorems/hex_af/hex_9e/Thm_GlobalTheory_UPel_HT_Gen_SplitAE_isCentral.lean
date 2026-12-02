-- Prove2me | Theorems.hex_af.hex_9e.Thm_GlobalTheory_UPel_HT_Gen_SplitAE_isCentral
-- name    : GlobalTheory.UPel.HT.Gen.SplitAE.isCentral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:42:07.183346+00:00
-- url     : https://prove2.me/theorems/af9eead2-fffe-5f28-a055-ef952e71cdb3
-- title:
--   Split AE: is Central
-- statement:
--   The Split AE construction uses the is Central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HarrisTaylorOrderSplitAlmostAllPrimes.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HarrisTaylorOrderSplitAlmostAllPrimes.lean#L26-L45

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfCentralIdem
import Definitions.hex_2e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAllStatement
import Definitions.hex_31.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapFCoe
import Definitions.hex_d5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTensorPadicIntEquivAdjoinOfFreeFiniteStatement
import Definitions.hex_66.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingOfIntegersTensorPadicEquivAdjoinStatement
import Definitions.hex_e1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HarrisTaylorOrderSplitAlmostAllPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.SplitAE
open NumberField GlobalTheory.LKInvGood
open scoped TensorProduct

theorem GlobalTheory.UPel.HT.Gen.SplitAE.isCentral (G : GDatum) : Algebra.IsCentral G.F (ℚ ⊗[ℤ] G.O) := by sorry
