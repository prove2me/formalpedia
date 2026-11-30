-- Prove2me | Theorems.hex_55.hex_7f.Thm_GlobalTheory_FiniteAlgIdem_exists_prod_sub_eq_zero
-- name    : GlobalTheory.FiniteAlgIdem.exists_prod_sub_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:37:11.249227+00:00
-- url     : https://prove2.me/theorems/557f1f5f-3873-41b4-bb7e-27f90452e13c
-- title:
--   Finite Alg Idem: exists prod sub eq zero
-- statement:
--   The Finite Alg Idem construction uses the exists prod sub eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAlgebraResiduePointIdempotentsOverOC.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAlgebraResiduePointIdempotentsOverOC.lean#L39-L48

import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_ba.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraResiduePointIdempotentsOverOC
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.FiniteAlgIdem
open Polynomial

theorem GlobalTheory.FiniteAlgIdem.exists_prod_sub_eq_zero {L : Type} [Field L] [IsAlgClosed L] {v : Valuation L NNReal}
    {O : Type} [CommRing O] [Algebra O L] (hv : v.Integers O) {A : Type} [CommRing A]
    [Algebra O A] [Algebra.IsIntegral O A] (a : A) :
    ∃ r : Multiset O, (r.map fun x => a - algebraMap O A x).prod = 0 := by sorry
