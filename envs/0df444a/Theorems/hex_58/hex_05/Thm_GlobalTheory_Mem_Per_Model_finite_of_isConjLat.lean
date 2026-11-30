-- Prove2me | Theorems.hex_58.hex_05.Thm_GlobalTheory_Mem_Per_Model_finite_of_isConjLat
-- name    : GlobalTheory.Mem.Per.Model.finite_of_isConjLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:51:02.745193+00:00
-- url     : https://prove2.me/theorems/580513e4-4db5-5c2e-bcc8-1f17f9e389fa
-- title:
--   Model: finite of is Conj Lat
-- statement:
--   The Model construction uses the finite of is Conj Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EisGEqZeroOfInfinite.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EisGEqZeroOfInfinite.lean#L77-L83

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Per GlobalTheory.Mem.Per.Model
variable {LL : Type} [Field LL] [NumberField LL]

theorem GlobalTheory.Mem.Per.Model.finite_of_isConjLat {emb s : LL →+* ℂ} {Λ Λ' : AddSubgroup ℂ} (h : IsConjLat emb s Λ Λ') :
    {w : ℂ | w ∈ Λ' ∧ w ≠ 0 ∧ ‖w‖ ≤ 1}.Finite := by sorry
