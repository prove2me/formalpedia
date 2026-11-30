-- Prove2me | Theorems.hex_b4.hex_39.Thm_GlobalTheory_RedFun_IsFrames_exists_mod
-- name    : GlobalTheory.RedFun.IsFrames.exists_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:14:07.315732+00:00
-- url     : https://prove2.me/theorems/b439edfa-d67b-50a9-a9f7-7e82649b1575
-- title:
--   Is Frames: exists mod
-- statement:
--   The Is Frames construction uses the exists mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L99-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L99-L119

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
variable {k G : Type} [Field k] [Group G] {Rk : Type} [CommRing Rk] [Algebra k Rk] {l n : ℕ} [NeZero n]
  {R : RingPG k l} {κ : k⸨X⸩ →+* Rk} {φ : Rk →ₐ[k] Rk} {a : G → (Rk →ₐ[k] Rk)} {g₀ : G} {ε : ZMod n → Rk}
  {Obj : Ob k G → Prop} {β : ∀ A : Ob k G, ZMod n → (Vc k A.m →+ Rk ⊗[k] (Fin A.m → k))}

theorem GlobalTheory.RedFun.IsFrames.exists_mod (H : IsFrames R κ φ a g₀ ε Obj β) (A : Ob k G) (hA : Obj A) :
    ∃ D : ModPG R n (Vc k A.m), (∀ i x, β A i (D.φ i x) = Phi φ A.m (β A (i - 1) x)) ∧
      ∀ i x, β A i (D.γ i x) = Act a A g₀ (β A i x) := by sorry
