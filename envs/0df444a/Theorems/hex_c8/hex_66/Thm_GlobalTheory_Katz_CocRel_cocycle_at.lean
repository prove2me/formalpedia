-- Prove2me | Theorems.hex_c8.hex_66.Thm_GlobalTheory_Katz_CocRel_cocycle_at
-- name    : GlobalTheory.Katz.CocRel.cocycle_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:48:46.362176+00:00
-- url     : https://prove2.me/theorems/c86619cb-5ac4-5ac6-a28a-34276509ad0d
-- title:
--   Coc Rel: cocycle at
-- statement:
--   The Coc Rel construction uses the cocycle at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveTwoCocycleCoeffRelationsOnePair.lean#L127-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveTwoCocycleCoeffRelationsOnePair.lean#L127-L171

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRules
import Definitions.hex_4c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveTwoCocycleCoeffRelationsOnePair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.CocRel
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}

theorem GlobalTheory.Katz.CocRel.cocycle_at (c : MvPowerSeries (Fin d ⊕ Fin d) R) (hc : cob2 (addLaw R d) c = 0)
    {u v t : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) (ht : ∀ i, constantCoeff (t i) = 0) :
    at2 c v t - at2 c (u + v) t + at2 c u (v + t) - at2 c u v = 0 := by sorry
