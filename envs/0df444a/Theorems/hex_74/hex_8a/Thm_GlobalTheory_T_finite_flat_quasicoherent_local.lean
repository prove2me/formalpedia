-- Prove2me | Theorems.hex_74.hex_8a.Thm_GlobalTheory_T_finite_flat_quasicoherent_local
-- name    : GlobalTheory.T.finite_flat_quasicoherent_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:39:57.314631+00:00
-- url     : https://prove2.me/theorems/748ab63f-caef-5306-b88a-bf31f9060b2b
-- title:
--   T: finite flat quasicoherent local
-- statement:
--   The T construction uses the finite flat quasicoherent local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFlatQuasicoherentLocalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFlatQuasicoherentLocalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatQuasicoherentLocal
import Mathlib
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_27.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatQuasicoherentLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open GlobalTheory GlobalTheory.QCoh
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_flat_quasicoherent_local : ∀ (O : Type) [CommRing O] {X Y : Scheme.{0}} [Algebra O Γ(X, ⊤)] [Algebra O Γ(Y, ⊤)] (f : Y ⟶ X), (∀ r : O, f.appTop (algebraMap O Γ(X, ⊤) r) = algebraMap O Γ(Y, ⊤) r) → ∀ (V : X.Opens) (n : ℕ), IsAffineOpen V → IsAffineOpen (f ⁻¹ᵁ V) → (letI := (f.app V).hom.toAlgebra; Module.Free Γ(X, V) Γ(Y, f ⁻¹ᵁ V) ∧ Module.Finite Γ(X, V) Γ(Y, f ⁻¹ᵁ V) ∧ Module.finrank Γ(X, V) Γ(Y, f ⁻¹ᵁ V) = n) → ∀ (G : X.Modules) [G.IsQuasicoherent], Module.length O (sectionsOn ((Scheme.Modules.pullback f).obj G) (f ⁻¹ᵁ V)) = n * Module.length O (sectionsOn G V) := by sorry
