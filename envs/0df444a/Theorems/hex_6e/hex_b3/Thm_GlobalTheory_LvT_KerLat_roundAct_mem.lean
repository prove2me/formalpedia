-- Prove2me | Theorems.hex_6e.hex_b3.Thm_GlobalTheory_LvT_KerLat_roundAct_mem
-- name    : GlobalTheory.LvT.KerLat.roundAct_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:40:58.273222+00:00
-- url     : https://prove2.me/theorems/6eb3f12b-f74e-502b-b063-8a0bc698215d
-- title:
--   Ker Lat: round Act mem
-- statement:
--   The Ker Lat construction uses the round Act mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L202-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L202-L205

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

theorem GlobalTheory.LvT.KerLat.roundAct_mem (R : Type) [CommRing R] {n : ℕ} (lam : DomWeight n)
    (k : GL (Fin n) R) (g : MvPolynomial (Fin n × Fin n) R) (hg : g ∈ delSq R n lam) :
    roundAct R n lam k g ∈ delSq R n lam := by sorry
