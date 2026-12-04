-- Prove2me | Theorems.hex_80.hex_02.Thm_GlobalTheory_KapSplitNorm_norm_iota_le_one
-- name    : GlobalTheory.KapSplitNorm.norm_iota_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:57.152084+00:00
-- url     : https://prove2.me/theorems/8002fc5c-6a46-505c-a00a-ad7a94de5d1e
-- title:
--   Kap Split Norm: norm iota le one
-- statement:
--   The Kap Split Norm construction uses the norm iota le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L20-L22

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

theorem GlobalTheory.KapSplitNorm.norm_iota_le_one (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (z : ℂ) (hz : IsIntegral ℤ z) : ‖ι z‖ ≤ 1 := by sorry
