-- Prove2me | Theorems.hex_5e.hex_f6.Thm_GlobalTheory_IdxTensor_cut_rankone
-- name    : GlobalTheory.IdxTensor.cut_rankone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:54:40.519505+00:00
-- url     : https://prove2.me/theorems/5ef670d3-aa6e-5fec-a105-19e26a8a7f26
-- title:
--   Idx Tensor: cut rankone
-- statement:
--   The Idx Tensor construction uses the cut rankone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexIdealRankOneTensorImageEqMap.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexIdealRankOneTensorImageEqMap.lean#L29-L32

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeterminantIndexIdealMapInjectiveEqColonStatement
import Definitions.hex_29.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeterminantSpanSpanEqGeneratorDetsStatement
import Definitions.hex_9a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneFgLatticeEqFractionalIdealSmulVectorStatement
import Definitions.hex_1d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentImagesOfRankOneLatticeStatement
import Definitions.hex_51.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColonPowMulCancelFgFractionalStatement
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColonOneSpanImageEqMapStatement
import Definitions.hex_a1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanScaledMappedRowDetsEqPowMulSpanStatement
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexIdealRankOneTensorImageEqMap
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
open NumberField
open GlobalTheory GlobalTheory.IdxTensor

theorem GlobalTheory.IdxTensor.cut_rankone : ∀ {K : Type} [Field K] [NumberField K] {m : ℕ} (ell : Submodule (𝓞 K) (Fin m → K)),
    ReciprocityTheory.GeometryOfNumbersTheory.latRank K ell = 1 → ell.FG →
    ∃ v : Fin m → K, v ≠ 0 ∧ ∃ 𝔟 : Submodule (𝓞 K) K, 𝔟.FG ∧ 𝔟 ≠ ⊥ ∧
      ∀ e, e ∈ ell ↔ ∃ β ∈ 𝔟, e = β • v := by sorry
