-- Prove2me | Theorems.hex_ce.hex_06.Thm_GlobalTheory_KapSplitNorm_norm_le_one_of_isIntegral
-- name    : GlobalTheory.KapSplitNorm.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:28:29.96661+00:00
-- url     : https://prove2.me/theorems/ce06ae30-e479-56ef-9e73-b9abab53c9c9
-- title:
--   Kap Split Norm: norm le one of is Integral
-- statement:
--   The Kap Split Norm construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L9-L13

import Mathlib
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ComplexPadicNormKappaSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory GlobalTheory.KapSplitNorm

theorem GlobalTheory.KapSplitNorm.norm_le_one_of_isIntegral {q : ℕ} [Fact q.Prime] {x : ℂ_[q]} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by sorry
