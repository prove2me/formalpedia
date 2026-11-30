-- Prove2me | Theorems.hex_63.hex_5f.Thm_UpperTheory_Reformulated_B_FiniteModuleImageInFiniteExtension_qb_fdmod
-- name    : UpperTheory.Reformulated.B.FiniteModuleImageInFiniteExtension.qb_fdmod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:21.23281+00:00
-- url     : https://prove2.me/theorems/635fecdf-b911-4dad-b827-fbac22836644
-- title:
--   Finite Module Image In Finite Extension: qb fdmod
-- statement:
--   The Finite Module Image In Finite Extension construction uses the qb fdmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/QuotientBasisFiniteModule.lean#L3-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/QuotientBasisFiniteModule.lean#L3-L24

import Mathlib
import Definitions.hex_3d.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_QuotientBasisFiniteModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.FiniteModuleImageInFiniteExtension.qb_fdmod :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {M : Type}
    [inst_1 : AddCommGroup M] [inst_2 : _root_.Module ℤ_[l] M] [Module.Finite ℤ_[l] M] (f : M →ₗ[ℤ_[l]] PadicAlgCl l),
    ∃ (K : IntermediateField ℚ_[l] (PadicAlgCl l)),
      FiniteDimensional ℚ_[l] ↥K ∧ ∀ (x : M), (f : M → PadicAlgCl l) x ∈ K := by sorry
