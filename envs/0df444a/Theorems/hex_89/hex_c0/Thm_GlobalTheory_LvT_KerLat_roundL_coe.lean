-- Prove2me | Theorems.hex_89.hex_c0.Thm_GlobalTheory_LvT_KerLat_roundL_coe
-- name    : GlobalTheory.LvT.KerLat.roundL_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:55:00.671182+00:00
-- url     : https://prove2.me/theorems/89c08a85-a953-5ce8-88f1-369704f23386
-- title:
--   Ker Lat: round L coe
-- statement:
--   The Ker Lat construction uses the round L coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L183-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L183-L184

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
open Formalism.BasicNotions

theorem GlobalTheory.LvT.KerLat.roundL_coe (R : Type) [CommRing R] (n : ℕ) (lam : DomWeight n) (g : GL (Fin n) R) :
    (fun f => roundL R n lam g f) = roundAct R n lam g := by sorry
