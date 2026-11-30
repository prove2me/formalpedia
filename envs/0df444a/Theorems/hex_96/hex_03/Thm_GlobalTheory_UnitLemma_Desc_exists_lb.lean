-- Prove2me | Theorems.hex_96.hex_03.Thm_GlobalTheory_UnitLemma_Desc_exists_lb
-- name    : GlobalTheory.UnitLemma.Desc.exists_lb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:48:50.515098+00:00
-- url     : https://prove2.me/theorems/960343e3-c6fe-415a-969a-3eb8752ba742
-- title:
--   Desc: exists lb
-- statement:
--   The Desc construction uses the exists lb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L61-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L61-L95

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
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial Classical
variable {K : UQ} (B : InvAlg K)

theorem GlobalTheory.UnitLemma.Desc.exists_lb (a : K.O) (ha : K.Small a) (T : K.E) (hT : T ≠ 0) :
    ∃ L : ℤ, ∀ n : ℤ, al K a ^ n * T ∈ (algebraMap K.O K.E).range → L ≤ n := by sorry
