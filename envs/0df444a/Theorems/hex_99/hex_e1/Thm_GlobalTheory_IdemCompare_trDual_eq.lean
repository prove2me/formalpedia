-- Prove2me | Theorems.hex_99.hex_e1.Thm_GlobalTheory_IdemCompare_trDual_eq
-- name    : GlobalTheory.IdemCompare.trDual_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:24.965467+00:00
-- url     : https://prove2.me/theorems/99e15212-8e65-48d2-a553-24061547c5ee
-- title:
--   Idem Compare: tr Dual eq
-- statement:
--   The Idem Compare construction uses the tr Dual eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L23-L26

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

theorem GlobalTheory.IdemCompare.trDual_eq {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ E) :
    trDual b = b.traceDual := by sorry
