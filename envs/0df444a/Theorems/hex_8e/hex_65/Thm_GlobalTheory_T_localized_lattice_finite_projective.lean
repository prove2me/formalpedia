-- Prove2me | Theorems.hex_8e.hex_65.Thm_GlobalTheory_T_localized_lattice_finite_projective
-- name    : GlobalTheory.T.localized_lattice_finite_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:50:49.169286+00:00
-- url     : https://prove2.me/theorems/8e653540-df4a-5bff-ae1c-5ea658052c16
-- title:
--   T: localized lattice finite projective
-- statement:
--   The T construction uses the localized lattice finite projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedLatticeFiniteProjectiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedLatticeFiniteProjectiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_44.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_4b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.PerfdLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localized_lattice_finite_projective : ∀ (A : Type) [CommRing A] (f : A) (h : ℕ) (L : Submodule A (Fin h → A)), (∀ x : Fin h → A, f • x ∈ L) → Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) L) ∧ Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) L) := by sorry
