-- Prove2me | Theorems.hex_6e.hex_6d.Thm_GlobalTheory_T_exists_ringHom_field_common_denom_of_mem_isAffineOpen
-- name    : GlobalTheory.T.exists_ringHom_field_common_denom_of_mem_isAffineOpen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:20:13.097489+00:00
-- url     : https://prove2.me/theorems/6e6d46ac-47d8-519d-ae09-cee50ffa841c
-- title:
--   T: exists ring Hom field common denom of mem is Affine Open
-- statement:
--   The T construction uses the exists ring Hom field common denom of mem is Affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenExistsFieldPointBasicOpenCommonDenomAlStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenExistsFieldPointBasicOpenCommonDenomAlStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c8.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenExistsFieldPointBasicOpenCommonDenomAl
import Mathlib
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenExistsFieldPointBasicOpenCommonDenomAlStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ringHom_field_common_denom_of_mem_isAffineOpen : ∀ {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (p : X), p ∈ U → ∃ (K : Type) (_ : Field K) (ψ : Γ(X, U) →+* K), (∀ g, ψ g ≠ 0 → p ∈ X.basicOpen g) ∧ ∀ (ι : Type) [Fintype ι] (m : ι → K), ∃ (a : ι → Γ(X, U)) (t : Γ(X, U)), ψ t ≠ 0 ∧ ∀ i, m i * ψ t = ψ (a i) := by sorry
