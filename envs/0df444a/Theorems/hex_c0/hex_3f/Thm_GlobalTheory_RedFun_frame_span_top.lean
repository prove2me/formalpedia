-- Prove2me | Theorems.hex_c0.hex_3f.Thm_GlobalTheory_RedFun_frame_span_top
-- name    : GlobalTheory.RedFun.frame_span_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:17:57.634779+00:00
-- url     : https://prove2.me/theorems/c03f2e7d-42ce-4997-bb06-0b3af889aef4
-- title:
--   Red Fun: frame span top
-- statement:
--   The Red Fun construction uses the frame span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L38-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L38-L57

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
variable {k : Type} [Field k] {Rk : Type} [CommRing Rk] [Algebra k Rk] {κ : k⸨X⸩ →+* Rk}

theorem GlobalTheory.RedFun.frame_span_top {ε : Rk} (hε : IsIdempotentElem ε) (h0 : ε ≠ 0) {m : ℕ}
    {β : Vc k m →+ Rk ⊗[k] (Fin m → k)} (h : IsFrame κ ε β) (S : Set (Vc k m))
    (hS : ∀ t, ε ⊗ₜ[k] t ∈ Submodule.span Rk (β '' S)) : Submodule.span k⸨X⸩ S = ⊤ := by sorry
