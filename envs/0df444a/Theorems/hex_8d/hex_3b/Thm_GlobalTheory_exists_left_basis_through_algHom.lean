-- Prove2me | Theorems.hex_8d.hex_3b.Thm_GlobalTheory_exists_left_basis_through_algHom
-- name    : GlobalTheory.exists_left_basis_through_algHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:33:33.006328+00:00
-- url     : https://prove2.me/theorems/8d3b666f-0adb-5bb4-8343-08617378d198
-- title:
--   Global Theory: exists left basis through alg Hom
-- statement:
--   The Global Theory construction uses the exists left basis through alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTheoremOfResolutionGaga.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTheoremOfResolutionGaga.lean#L9-L23

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTheoremOfResolutionGaga
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
open GlobalTheory

theorem GlobalTheory.exists_left_basis_through_algHom : ∀ (L : Type) [Field L] [NumberField L] (C : Type) [Ring C] [Algebra ℚ C] [FiniteDimensional ℚ C]
    (ι : L →ₐ[ℚ] C), ∃ (r : ℕ) (e : Fin r → C), ∀ x : C, ∃! c : Fin r → L, x = ∑ i, ι (c i) * e i := by sorry
