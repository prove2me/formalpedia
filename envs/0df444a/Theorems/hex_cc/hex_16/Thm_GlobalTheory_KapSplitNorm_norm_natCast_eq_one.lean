-- Prove2me | Theorems.hex_cc.hex_16.Thm_GlobalTheory_KapSplitNorm_norm_natCast_eq_one
-- name    : GlobalTheory.KapSplitNorm.norm_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:59:20.268588+00:00
-- url     : https://prove2.me/theorems/cc1631be-1bc6-5870-80c6-043f0807fe54
-- title:
--   Kap Split Norm: norm nat Cast eq one
-- statement:
--   The Kap Split Norm construction uses the norm nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L15-L18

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

theorem GlobalTheory.KapSplitNorm.norm_natCast_eq_one (q : ℕ) [Fact q.Prime] (n : ℕ) (hn : ¬ q ∣ n) : ‖((n : ℕ) : ℂ_[q])‖ = 1 := by sorry
