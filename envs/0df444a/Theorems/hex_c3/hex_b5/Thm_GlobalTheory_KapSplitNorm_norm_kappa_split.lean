-- Prove2me | Theorems.hex_c3.hex_b5.Thm_GlobalTheory_KapSplitNorm_norm_kappa_split
-- name    : GlobalTheory.KapSplitNorm.norm_kappa_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:37.473542+00:00
-- url     : https://prove2.me/theorems/c3b5506c-136c-5697-bb83-e73a9d1c3fb4
-- title:
--   Kap Split Norm: norm kappa split
-- statement:
--   The Kap Split Norm construction uses the norm kappa split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L64-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L64-L86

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

theorem GlobalTheory.KapSplitNorm.norm_kappa_split : ∀ (D : D7) (γ₀ : IsoK D) (k : KapChoice γ₀) (q : ℕ) [Fact q.Prime], SplitK D q →
    ∀ ι : ℂ ≃+* ℂ_[q], ‖ι k.kappa‖ = ‖ι (k.rt q)‖ ^ (-(k.yP q)) := by sorry
