-- Prove2me | Theorems.hex_69.hex_83.Thm_GlobalTheory_DeRhamHodgeTateGoodPrimes_onObj_aux3At_of_knownResults
-- name    : GlobalTheory.DeRhamHodgeTateGoodPrimes.onObj_aux3At_of_knownResults
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:52:53.803332+00:00
-- url     : https://prove2.me/theorems/698328de-d95b-5f39-930a-c7a99204cd10
-- title:
--   De Rham Hodge Tate Good Primes: on Obj aux3 At of known Results
-- statement:
--   The De Rham Hodge Tate Good Primes construction uses the on Obj aux3 At of known Results property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamMinusHodgeTateGoodPrimes.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamMinusHodgeTateGoodPrimes.lean#L21-L31

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPrismaticStatement
import Definitions.hex_4c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutesStatement
import Definitions.hex_d2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConsStatementOfPrismaticStatement
import Definitions.hex_c0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalAtOfLocalRootsStatement
import Definitions.hex_7e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStatementOfChainStatement
import Definitions.hex_2f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermStatementOfAlterationStatement
import Definitions.hex_bb.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamMinusHodgeTateGoodPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.DeRhamHodgeTateGoodPrimes

theorem GlobalTheory.DeRhamHodgeTateGoodPrimes.onObj_aux3At_of_knownResults : HypothesesXH → Hypotheses2 → HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd →
    OnObj fun _ O _ _ _ _ => DeRhamMinusHodgeTateGoodPrimesAt O.Y := by sorry
