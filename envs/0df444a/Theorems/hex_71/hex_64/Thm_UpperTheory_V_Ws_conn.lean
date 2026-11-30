-- Prove2me | Theorems.hex_71.hex_64.Thm_UpperTheory_V_Ws_conn
-- name    : UpperTheory.V.Ws.conn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:33:38.093853+00:00
-- url     : https://prove2.me/theorems/71648106-0b1d-5cb5-8c60-989e3b486732
-- title:
--   Ws: conn
-- statement:
--   The Ws construction uses the conn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/AlgHomResUnique.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/AlgHomResUnique.lean#L56-L68

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_1c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AlgHomResUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.conn :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (Φ : Fr O Γ) (l : ℕ) [Fact l.Prime] {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] (a : O →+* Λ), Φ.Std l a → ∀ (X : Space Φ a) (J : Ideal X.B) (x x' : X.A →ₐ[Λ] ResidueField Λ),
      Φ.Linked ((residue Λ).comp a) (X.P.map (x : X.A →+* ResidueField Λ)) (X.P.map (x' : X.A →+* ResidueField Λ)) →
      (X.AllIn J (RingHom.ker x) → X.SomeIn J (RingHom.ker x')) ∧ (X.AllIn J (RingHom.ker x') → X.SomeIn J (RingHom.ker x)) := by sorry
