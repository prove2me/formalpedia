-- Prove2me | Theorems.hex_65.hex_51.Thm_GlobalTheory_Proof_unipotentRadicals_act_affine_unfoldingSpaces_affine_action
-- name    : GlobalTheory.Proof.unipotentRadicals_act_affine_unfoldingSpaces.affine_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:21:51.380055+00:00
-- url     : https://prove2.me/theorems/655187ac-b0e0-5cf4-b038-1394c552cfc9
-- title:
--   unipotent Radicals act affine unfolding Spaces: affine action
-- statement:
--   The unipotent Radicals act affine unfolding Spaces construction uses the affine action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnipotentRadicalsActAffineUnfoldingSpaces.lean#L81-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnipotentRadicalsActAffineUnfoldingSpaces.lean#L81-L152

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.unipotentRadicals_act_affine_unfoldingSpaces
variable {F : Type} [Field F] {n' c' n c : ℕ}

theorem GlobalTheory.Proof.unipotentRadicals_act_affine_unfoldingSpaces.affine_action : (∀ (F : Type) [Field F] (n' c' n c : ℕ), 1 ≤ c → c' = c + 1 → ∀ (xj : (Fin n' → F) →ₗ[F] (Fin n → F)) (x : (Fin (n' + c') → F) →ₗ[F] (Fin (n + c) → F)), (∃ t : Loc.FC n' c' n c → F, x = Loc.xx1 xj t) ↔ ((∀ v, x (Loc.inX F n' c' v) = Loc.inX F n c (xj v)) ∧ x (Loc.eN F (n' + c') n') = Loc.eN F (n + c) n ∧ ∀ s : ℕ, x (Loc.eN F (n' + c') (n' + s)) - Loc.eN F (n + c) (n + s) ∈ Loc.Ufl F n c s)) → ∀ (F : Type) [Field F] (n' c' n c : ℕ), 1 ≤ c → c' = c + 1 → ∀ r ∈ Loc.R1 F n c, ∀ r' ∈ Loc.R1 F n' c', ∀ xj' : (Fin n' → F) →ₗ[F] (Fin n → F), ∃ (xj : (Fin n' → F) →ₗ[F] (Fin n → F)) (T : (Loc.FC n' c' n c → F) ≃ₗ[F] (Loc.FC n' c' n c → F)) (b : Loc.FC n' c' n c → F), ∀ t, r.toLinearMap ∘ₗ Loc.xx1 xj t ∘ₗ r'.toLinearMap = Loc.xx1 xj' (T t + b) := by sorry
