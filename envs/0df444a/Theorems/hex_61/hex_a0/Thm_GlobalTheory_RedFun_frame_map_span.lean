-- Prove2me | Theorems.hex_61.hex_a0.Thm_GlobalTheory_RedFun_frame_map_span
-- name    : GlobalTheory.RedFun.frame_map_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:13:46.126928+00:00
-- url     : https://prove2.me/theorems/61a0501f-9f6f-53f4-9a22-700bfdaa78bc
-- title:
--   Red Fun: frame map span
-- statement:
--   The Red Fun construction uses the frame map span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L59-L68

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

theorem GlobalTheory.RedFun.frame_map_span {m m' : ℕ} (β : Vc k m →+ Rk ⊗[k] (Fin m → k))
    (β' : Vc k m' →+ Rk ⊗[k] (Fin m' → k))
    (T : Rk ⊗[k] (Fin m → k) →+ Rk ⊗[k] (Fin m' → k)) (s : Rk → Rk)
    (hT : ∀ r y, T (r • y) = s r • T y) (u : Vc k m → Vc k m') (hu : ∀ x, β' (u x) = T (β x))
    {y} (hy : y ∈ Submodule.span Rk (Set.range β)) : T y ∈ Submodule.span Rk (β' '' Set.range u) := by sorry
