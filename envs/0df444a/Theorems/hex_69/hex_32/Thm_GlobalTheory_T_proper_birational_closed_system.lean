-- Prove2me | Theorems.hex_69.hex_32.Thm_GlobalTheory_T_proper_birational_closed_system
-- name    : GlobalTheory.T.proper_birational_closed_system
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:08:25.988927+00:00
-- url     : https://prove2.me/theorems/6932a491-6aef-5620-bf27-2269fd1c5096
-- title:
--   T: proper birational closed system
-- statement:
--   The T construction uses the proper birational closed system property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperBirationalClosedSystemStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperBirationalClosedSystemStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalClosedSystem
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e0.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalClosedSystemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.proper_birational_closed_system : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsLocallyNoetherian X] (J : X.IdealSheafData) {Z : Scheme.{0}} [Z.Over (Spec (.of A))] (ψ : Z ⟶ J.subscheme), IsProper ψ → (ψ ≫ J.subschemeι) ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)) → ∀ (W : J.subscheme.Opens), IsIso (ψ ∣_ W) → ∀ {E : X.Modules}, IsCoherent E → ∀ {S : ℕ → Subobject E}, ClosedSys I E S → (∀ e, Killed J (S e)) → ∀ (B : Subobject ((Scheme.Modules.pullback (ψ ≫ J.subschemeι)).obj E)), (∀ e, B ⊔ powSub I _ (e + 1) = pullSys I (ψ ≫ J.subschemeι) E S e) → ∀ (V : X.affineOpens) (f : Γ(X, V)), J.subschemeι ⁻¹ᵁ X.basicOpen f ≤ W → ∀ x ∈ secs (adjKer (ψ ≫ J.subschemeι) B) V, ∃ k : ℕ, ∀ n, f ^ k • x ∈ secs (S n) V := by sorry
