-- Prove2me | Theorems.hex_c7.hex_5a.Thm_UpperTheory_V_Ws_tan_lowest
-- name    : UpperTheory.V.Ws.tan_lowest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:47:07.762524+00:00
-- url     : https://prove2.me/theorems/c75a8f30-fefc-595c-8bfe-b292b5277dd8
-- title:
--   Ws: tan lowest
-- statement:
--   The Ws construction uses the tan lowest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedTanFlow.lean#L55-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedTanFlow.lean#L55-L91

import Definitions.hex_40.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanDefs
import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws

theorem UpperTheory.V.Ws.tan_lowest : ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] (Φ : Fr O Γ) {k : Type} [Field k] (S : Finset (ℤ × ℤ)) (c c₀ : PD Φ.ι Γ k) (m : Fin 4 → ℤ), Symp m →
      (∀ g, Lim m (c.r g) (c₀.r g)) → (∀ v, Lim m (c.n v) (c₀.n v)) → ∀ p : ℤ, ∀ x ∈ Φ.Tan S c,
      (∀ g, FGe m p (x.1 g)) → (∀ v, FGe m p (x.2 v)) → Φ.cmpT m p x ∈ Φ.Tan S c₀ := by sorry
