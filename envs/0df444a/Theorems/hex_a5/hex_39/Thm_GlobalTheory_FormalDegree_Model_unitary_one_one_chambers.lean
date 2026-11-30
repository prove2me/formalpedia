-- Prove2me | Theorems.hex_a5.hex_39.Thm_GlobalTheory_FormalDegree_Model_unitary_one_one_chambers
-- name    : GlobalTheory.FormalDegree.Model.unitary_one_one_chambers
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:55.546918+00:00
-- url     : https://prove2.me/theorems/a539fbbc-fe73-5491-918a-d2ede1e95341
-- title:
--   Model: unitary one one chambers
-- statement:
--   The Model construction uses the unitary one one chambers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/UnitaryOneOneChambers.lean#L267-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/UnitaryOneOneChambers.lean#L267-L281

import Mathlib
import Definitions.hex_f4.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__SubmatrixMemUJsetIff_2a19d0d76c348cec
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.FormalDegree GlobalTheory.FormalDegree.Model

theorem GlobalTheory.FormalDegree.Model.unitary_one_one_chambers (k : ℝ) (hk : 1 ≤ k) :
    Formalism.QuantumDeterminants.lowK (![true, false] ∘ (1 : Equiv.Perm (Fin 2))) ![k - 1 / 2, 1 / 2] = ![k, 0] ∧
    Formalism.QuantumDeterminants.lowK (![true, false] ∘ (Equiv.swap (0 : Fin 2) 1)) ![k - 1 / 2, 1 / 2] = ![k, 0] ∧
    Formalism.QuantumDeterminants.fdegHC ![k - 1 / 2, 1 / 2] = k - 1 := by sorry
