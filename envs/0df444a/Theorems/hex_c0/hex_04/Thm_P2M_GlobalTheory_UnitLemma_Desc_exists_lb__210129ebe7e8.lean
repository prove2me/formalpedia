-- Prove2me | Theorems.hex_c0.hex_04.Thm_P2M_GlobalTheory_UnitLemma_Desc_exists_lb__210129ebe7e8
-- name    : P2M_GlobalTheory_UnitLemma_Desc_exists_lb__210129ebe7e8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:20:15.773447+00:00
-- url     : https://prove2.me/theorems/c004c634-37ff-40c1-abd4-8ce875774542
-- title:
--   P2 M Global Theory Unit Lemma Desc exists lb  210129ebe7e8: P2 M Global Theory Unit Lemma Desc exists lb  210129ebe7e8
-- statement:
--   The P2 M Global Theory Unit Lemma Desc exists lb  210129ebe7e8 construction uses the P2 M Global Theory Unit Lemma Desc exists lb  210129ebe7e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L147-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L147-L164

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_19.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLatticesIdempotentPositionBoundedStatement
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStableStatement
import Definitions.hex_a8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStableLatticesDifferenceTermNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial Classical
variable {K : UQ} (B : InvAlg K)

theorem P2M_GlobalTheory_UnitLemma_Desc_exists_lb__210129ebe7e8 (a : K.O) (ha : K.Small a) (e : B.A) (he : IsIdempotentElem e) (he0 : e ≠ 0) (N : ℕ)
    (s : B.A) : ∃ L0 : ℤ, IsUnit s → ∀ (M : Submodule K.O B.A) (n : ℤ),
      (∀ r : B.A, IsIntegral K.O r → al K a ^ (n + N) • (e * r) ∈ M) → InDual B s M → L0 ≤ n := by sorry

alias «GlobalTheory».«UnitLemma».«Desc».«exists_lb'» := P2M_GlobalTheory_UnitLemma_Desc_exists_lb__210129ebe7e8
