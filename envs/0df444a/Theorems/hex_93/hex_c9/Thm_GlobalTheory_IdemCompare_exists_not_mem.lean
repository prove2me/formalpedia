-- Prove2me | Theorems.hex_93.hex_c9.Thm_GlobalTheory_IdemCompare_exists_not_mem
-- name    : GlobalTheory.IdemCompare.exists_not_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:41:45.672143+00:00
-- url     : https://prove2.me/theorems/93c9f5f0-e156-4bcd-ac09-919489ab0d96
-- title:
--   Idem Compare: exists not mem
-- statement:
--   The Idem Compare construction uses the exists not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L229-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L229-L233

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
omit [NumberField E]

theorem GlobalTheory.IdemCompare.exists_not_mem {w : HeightOneSpectrum (𝓞 E)} {Q : Ideal (𝓞 E)}
    (h : w.asIdeal ⊔ Q = ⊤) : ∃ s ∈ Q, s ∉ w.asIdeal := by sorry
