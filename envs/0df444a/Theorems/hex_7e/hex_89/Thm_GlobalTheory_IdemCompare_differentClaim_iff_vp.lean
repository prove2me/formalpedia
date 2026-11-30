-- Prove2me | Theorems.hex_7e.hex_89.Thm_GlobalTheory_IdemCompare_differentClaim_iff_vp
-- name    : GlobalTheory.IdemCompare.differentClaim_iff_vp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:40.98026+00:00
-- url     : https://prove2.me/theorems/7e89cd9b-878e-497f-bee7-0b5ea796a484
-- title:
--   Idem Compare: different Claim iff vp
-- statement:
--   The Idem Compare construction uses the different Claim iff vp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L235-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L235-L333

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]

theorem GlobalTheory.IdemCompare.differentClaim_iff_vp {ι : Type} [Fintype ι] (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C) :
    DifferentClaim b τ ↔ DifferentClaim_vp b τ := by sorry
