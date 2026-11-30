-- Prove2me | Theorems.hex_97.hex_b9.Thm_GlobalTheory_UnitLemma_Desc_exists_ub
-- name    : GlobalTheory.UnitLemma.Desc.exists_ub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:15:30.307757+00:00
-- url     : https://prove2.me/theorems/97b9dfa0-a734-5271-9f13-4d66c23e2a29
-- title:
--   Desc: exists ub
-- statement:
--   The Desc construction uses the exists ub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L127-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L127-L145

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

theorem GlobalTheory.UnitLemma.Desc.exists_ub (a : K.O) (ha : K.Small a) (e : B.A) (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (y : B.A) : ∃ H : ℤ, IsUnit y → ∀ n : ℤ, IsIntegral K.O (al K a ^ (-n) • (e * y)) → n ≤ H := by sorry
