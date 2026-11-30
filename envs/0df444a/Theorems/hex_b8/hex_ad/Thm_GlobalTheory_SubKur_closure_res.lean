-- Prove2me | Theorems.hex_b8.hex_ad.Thm_GlobalTheory_SubKur_closure_res
-- name    : GlobalTheory.SubKur.closure_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:55:32.694344+00:00
-- url     : https://prove2.me/theorems/b8ad04b6-31b9-48e1-97fd-319d3ec23360
-- title:
--   Sub Kur: closure res
-- statement:
--   The Sub Kur construction uses the closure res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedSubfieldCriterion.lean#L120-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedSubfieldCriterion.lean#L120-L138

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_09.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubKur
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM Filter Topology
variable {l : ℕ} [Fact l.Prime]
variable (F : Subfield ℂ_[l]) (N : ℕ)

theorem GlobalTheory.SubKur.closure_res (h1 : ∀ x ∈ F, ‖x‖ < 1 → ‖x‖ ≤ ‖(l : ℂ_[l])‖)
    (h2 : ∀ x ∈ F, ‖x‖ ≤ 1 → ‖x ^ (l ^ N) - x‖ < 1) :
    ∀ y ∈ F.topologicalClosure, ‖y‖ ≤ 1 → ‖y ^ (l ^ N) - y‖ ≤ ‖(l : ℂ_[l])‖ := by sorry
