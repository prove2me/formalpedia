-- Prove2me | Theorems.hex_cd.hex_10.Thm_GlobalTheory_CompanionTheory_GE_core_integral_step
-- name    : GlobalTheory.CompanionTheory.GE.core_integral_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:24:36.119992+00:00
-- url     : https://prove2.me/theorems/cd10a027-bd2d-5c28-af99-8a52e7d7539f
-- title:
--   GE: core integral step
-- statement:
--   The GE construction uses the core integral step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalExistenceProperPushforward.lean#L21-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalExistenceProperPushforward.lean#L21-L55

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_3f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPushforwardCoherentStatement
import Definitions.hex_46.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullbackStatement
import Definitions.hex_3e.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperSupportPullbackSystemStatement
import Definitions.hex_7a.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardClosedSystemUnseenStatement
import Definitions.hex_f9.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPullbackSystemQuasicoherentStatement
import Definitions.hex_b9.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonemptyOpenIdealNotNilpotentStatement
import Definitions.hex_d7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerKillsSystemStatement
import Definitions.hex_e0.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalClosedSystemStatement
import Definitions.hex_76.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProperPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.core_integral_step : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A), IsAdicComplete I A → ∀ {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsSeparated (X ↘ Spec (.of A))] [LocallyOfFiniteType (X ↘ Spec (.of A))] [QuasiCompact (X ↘ Spec (.of A))] (J : X.IdealSheafData) [IsIntegral J.subscheme] {Z : Scheme.{0}} [Z.Over (Spec (.of A))], Statement I (⊥ : Z.IdealSheafData) → ∀ (ψ : Z ⟶ J.subscheme), IsProper ψ → (ψ ≫ J.subschemeι) ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)) → ∀ (W : J.subscheme.Opens), (W : Set J.subscheme).Nonempty → IsIso (ψ ∣_ W) → ∀ {E : X.Modules}, IsCoherent E → ∀ {S : ℕ → Subobject E}, ClosedSys I E S → (∀ e, Killed J (S e)) → PropSupp A (S 0) → ∃ (D : Subobject E) (c : ℕ) (J' : X.IdealSheafData), (D : X.Modules).IsQuasicoherent ∧ PropSupp A D ∧ (∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1)) ∧ J < J' ∧ ∀ (n : ℕ) (U : X.affineOpens) (a : Γ(X, U)), a ∈ J'.ideal U → ∀ x ∈ secs D U, a • x ∈ secs (S n) U := by sorry
