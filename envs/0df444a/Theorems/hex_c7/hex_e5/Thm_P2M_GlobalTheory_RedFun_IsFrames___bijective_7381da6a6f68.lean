-- Prove2me | Theorems.hex_c7.hex_e5.Thm_P2M_GlobalTheory_RedFun_IsFrames___bijective_7381da6a6f68
-- name    : P2M_GlobalTheory_RedFun_IsFrames___bijective_7381da6a6f68
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:52.574325+00:00
-- url     : https://prove2.me/theorems/c7e51683-e107-4b0d-8690-2c089b1caad6
-- title:
--   P2 M Global Theory Red Fun Is Frames   bijective 7381da6a6f68: P2 M Global Theory Red Fun Is Frames   bijective 7381da6a6f68
-- statement:
--   The P2 M Global Theory Red Fun Is Frames   bijective 7381da6a6f68 construction uses the P2 M Global Theory Red Fun Is Frames   bijective 7381da6a6f68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L136-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L136-L151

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

theorem P2M_GlobalTheory_RedFun_IsFrames___bijective_7381da6a6f68 (H : IsFrames R κ φ a g₀ ε Obj β) : Function.Bijective R.γ := by sorry

alias «GlobalTheory».«RedFun».«IsFrames».«γ_bijective» := P2M_GlobalTheory_RedFun_IsFrames___bijective_7381da6a6f68
