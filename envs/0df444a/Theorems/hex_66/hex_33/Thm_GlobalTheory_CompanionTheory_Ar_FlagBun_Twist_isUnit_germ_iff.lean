-- Prove2me | Theorems.hex_66.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_isUnit_germ_iff
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.isUnit_germ_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:16:29.634607+00:00
-- url     : https://prove2.me/theorems/66339028-4cd2-47af-9e81-f11aa3e39d31
-- title:
--   Twist: is Unit germ iff
-- statement:
--   The Twist construction uses the is Unit germ iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L20-L33

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.isUnit_germ_iff (h : IsCptGen ξ) {U : X.Opens} (θ : Γ(X, U) →+* Ω)
    (hθ : ∀ (q : Cpt ξ) (hq : q.1 ∈ U) (r : Γ(X, U)), genMap ξ q ((X.presheaf.germ U q.1 hq).hom r) = θ r)
    (q : Cpt ξ) (hq : q.1 ∈ U) (r : Γ(X, U)) :
    IsUnit ((X.presheaf.germ U q.1 hq).hom r) ↔ unitAt ξ q (θ r) := by sorry
