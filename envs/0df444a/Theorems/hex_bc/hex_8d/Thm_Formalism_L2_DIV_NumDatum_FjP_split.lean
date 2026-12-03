-- Prove2me | Theorems.hex_bc.hex_8d.Thm_Formalism_L2_DIV_NumDatum_FjP_split
-- name    : Formalism.L2.DIV.NumDatum.FjP_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:36:21.703571+00:00
-- url     : https://prove2.me/theorems/bc8d2bbf-e663-50df-a876-89b444628473
-- title:
--   Num Datum: Fj P split
-- statement:
--   The Num Datum construction uses the Fj P split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLemmas.lean#L183-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLemmas.lean#L183-L189

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
variable (j : ℕ) {p : ℕ}

theorem Formalism.L2.DIV.NumDatum.FjP_split (hg : ¬ (p = N.g 0 ∨ p = N.g 1)) (hc : N.cls p = PrimeClass.splitK ∨ N.cls p = PrimeClass.ram2 ∨
    N.cls p = PrimeClass.ramQ) : N.FjP j p = 0 := by sorry
