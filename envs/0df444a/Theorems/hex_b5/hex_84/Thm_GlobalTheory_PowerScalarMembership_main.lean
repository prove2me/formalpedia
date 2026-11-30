-- Prove2me | Theorems.hex_b5.hex_84.Thm_GlobalTheory_PowerScalarMembership_main
-- name    : GlobalTheory.PowerScalarMembership.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:30:02.758644+00:00
-- url     : https://prove2.me/theorems/b5843dcd-7d3d-4470-bd54-f979cb681a33
-- title:
--   Power Scalar Membership: main
-- statement:
--   The Power Scalar Membership construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowSmulMemOfLe.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowSmulMemOfLe.lean#L40-L50

import Mathlib
import Definitions.hex_62.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerScalarMembership

theorem GlobalTheory.PowerScalarMembership.main : ∀ {LL O : Type} [inst : Field LL] [inst_1 : CommRing O] [inst_2 : Algebra O LL] [TopologicalSpace LL] {V : Type} [inst_4 : AddCommGroup V] [inst_5 : Module LL V] [inst_6 : Module O V] [IsScalarTower O LL V] (c : O), (∀ (a : LL), ∃ (k : ℕ) (b : O), (Algebra.algebraMap O LL : O → LL) b = (Algebra.algebraMap O LL : O → LL) c ^ k * a) → ∀ (L S : Submodule O V), Submodule.span LL (↑L : Set V) = ⊤ → Submodule.FG S → ∃ (m : ℕ), ∀ x ∈ S, c ^ m • x ∈ L := by sorry
