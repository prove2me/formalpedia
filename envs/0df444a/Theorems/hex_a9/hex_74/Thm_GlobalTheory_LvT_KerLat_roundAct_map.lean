-- Prove2me | Theorems.hex_a9.hex_74.Thm_GlobalTheory_LvT_KerLat_roundAct_map
-- name    : GlobalTheory.LvT.KerLat.roundAct_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:50:19.67314+00:00
-- url     : https://prove2.me/theorems/a974f67b-a714-58b1-9ec0-4cf813f6b8f1
-- title:
--   Ker Lat: round Act map
-- statement:
--   The Ker Lat construction uses the round Act map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L189-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L189-L200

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

theorem GlobalTheory.LvT.KerLat.roundAct_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (lam : DomWeight n)
    (k : GL (Fin n) R) (g : MvPolynomial (Fin n × Fin n) R) :
    roundAct S n lam (Matrix.GeneralLinearGroup.map φ k) (map φ g) = map φ (roundAct R n lam k g) := by sorry
