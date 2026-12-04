-- Prove2me | Theorems.hex_d4.hex_7f.Thm_GlobalTheory_HodgeTateGlobal_sum_high
-- name    : GlobalTheory.HodgeTateGlobal.sum_high
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:37.522102+00:00
-- url     : https://prove2.me/theorems/d47ffebf-5a62-5dd8-9e2c-d2743c35b059
-- title:
--   Hodge Tate Global: sum high
-- statement:
--   The Hodge Tate Global construction uses the sum high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L65-L73

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal

theorem GlobalTheory.HodgeTateGlobal.sum_high {A : Type*} [AddCommMonoid A] {N r j : ℕ} (hr : r = N - j) (f : Fin r → A) (g : Fin N → A)
    (h : ∀ (l : Fin r) (i : Fin N), (i : ℕ) = j + l → f l = g i) :
    ∑ l, f l = ∑ i ∈ univ.filter (fun i : Fin N => j ≤ (i : ℕ)), g i := by sorry
