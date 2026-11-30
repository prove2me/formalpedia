-- Prove2me | Theorems.hex_b3.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_core
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:01:54.072959+00:00
-- url     : https://prove2.me/theorems/b365601e-856d-553e-be82-b2dfc6ec40f4
-- title:
--   Cnt: core
-- statement:
--   The Cnt construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulPsiGUp.lean#L151-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulPsiGUp.lean#L151-L268

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.core (p n' : ℕ) (h : Res (p : W) F) (hq : Nat.card F = p ^ n') (N g i : ℕ)
    (gA : Matrix (Fin N) (Fin N) Qq) (hgA : IsUnit gA.det) (gB : Matrix (Fin (N + g)) (Fin (N + g)) Qq)
    (hgB : IsUnit gB.det) (x : Matrix (Fin (N + g)) (Fin N) Qq) :
    Nat.card {B1 : Submodule W (Fin (N + g) → Qq) // IsEdge p n' i ⟨B1, colSpan W gB⟩ ∧
        ∀ y ∈ colSpan W gA, x.mulVec y ∈ B1} =
      ∑ l ∈ Finset.range (i + 1), (p ^ n') ^ ((i - l) * (g - l)) * Formalism.G0.gaussBinom (p ^ n') g l *
        Nat.card {A1 : Submodule W (Fin N → Qq) // IsEdge p n' (i - l) ⟨colSpan W gA, A1⟩ ∧
          ∀ y ∈ A1, x.mulVec y ∈ colSpan W gB} := by sorry
