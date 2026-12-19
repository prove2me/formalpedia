-- Prove2me | Theorems.hex_c5.hex_67.Thm_UpperTheory_Reformulated_B_LocalSmoothExtension_exists_smooth_eq
-- name    : UpperTheory.Reformulated.B.LocalSmoothExtension.exists_smooth_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:41:57.247735+00:00
-- url     : https://prove2.me/theorems/c567302d-6938-5469-8a71-2d5036421027
-- title:
--   Local Smooth Extension: exists smooth eq
-- statement:
--   The Local Smooth Extension construction uses the exists smooth eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TowerBaseChange.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TowerBaseChange.lean#L6-L12

import Mathlib
import Definitions.hex_99.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ShiftOf
import Definitions.hex_c9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPermOfNotInjective
import Definitions.hex_0a.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AbsoluteValueAlt
import Definitions.hex_6b.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TowerBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LocalSmoothExtension.exists_smooth_eq : ∀ {K : Type} [Field K] [NumberField K] {n : ℕ}
    {U : Set (GlobalTheory.CuspRep.Lie K n)}, IsOpen U →
    ∀ {F : GlobalTheory.CuspRep.Lie K n → ℂ}, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U →
    ∀ {x : GlobalTheory.CuspRep.Lie K n}, x ∈ U →
      ∃ G : GlobalTheory.CuspRep.Lie K n → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ G =ᶠ[nhds x] F := by sorry
