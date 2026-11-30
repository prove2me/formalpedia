-- Prove2me | Theorems.hex_94.hex_bf.Thm_GlobalTheory_LvT_KerLat_mulVec_std
-- name    : GlobalTheory.LvT.KerLat.mulVec_std
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:40:56.534152+00:00
-- url     : https://prove2.me/theorems/94bf5a83-4dfa-5bc6-bfe0-01515895d8b3
-- title:
--   Ker Lat: mul Vec std
-- statement:
--   The Ker Lat construction uses the mul Vec std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L269-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L269-L274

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
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}

theorem GlobalTheory.LvT.KerLat.mulVec_std (A : Matrix (Fin n) (Fin n) Lc.K) (hA : ∀ a b, A a b ∈ Lc.O) (x : Fin n → Lc.K)
    (hx : x ∈ Lc.std n) : A.mulVec x ∈ Lc.std n := by sorry
