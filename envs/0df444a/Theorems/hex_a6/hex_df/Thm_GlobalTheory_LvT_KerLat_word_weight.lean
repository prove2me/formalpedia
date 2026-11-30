-- Prove2me | Theorems.hex_a6.hex_df.Thm_GlobalTheory_LvT_KerLat_word_weight
-- name    : GlobalTheory.LvT.KerLat.word_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:41:02.214652+00:00
-- url     : https://prove2.me/theorems/a6dfb44c-f513-59dc-a57b-82bbf4b09453
-- title:
--   Ker Lat: word weight
-- statement:
--   The Ker Lat construction uses the word weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L149-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L149-L175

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

theorem GlobalTheory.LvT.KerLat.word_weight {n : ℕ} (hn : 0 < n) (ν : Fin n → ℕ) (hν : Antitone ν)
    (w : List (Fin n × Fin n × ℕ)) :
    ∃ μ : Fin n → ℕ, μ ⟨0, hn⟩ ≤ ν ⟨0, hn⟩ ∧
      IsWeightedHomogeneous (rowW n n) (applyWord ℂ w (hw ℂ le_rfl ν)) μ := by sorry
