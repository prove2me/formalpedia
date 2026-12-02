-- Prove2me | Theorems.hex_a8.hex_b9.Thm_GlobalTheory_T_finiteAdelicDoubleCosets_of_rational_SL_subgroup
-- name    : GlobalTheory.T.finiteAdelicDoubleCosets_of_rational_SL_subgroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:33:25.749613+00:00
-- url     : https://prove2.me/theorems/a8b9513b-ebb0-507a-b815-493548c8ebcb
-- title:
--   T: finite Adelic Double Cosets of rational SL subgroup
-- statement:
--   The T construction uses the finite Adelic Double Cosets of rational SL subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FiniteAdelicDoubleCosetsOfRationalSLSubgroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FiniteAdelicDoubleCosetsOfRationalSLSubgroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteAdelicDoubleCosetsOfRationalSLSubgroup
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_8b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteAdelicDoubleCosetsOfRationalSLSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteAdelicDoubleCosets_of_rational_SL_subgroup : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (R : Type) [CommRing R] [Algebra ℚ R] (R₀ : Subring R), IsQGroup Γ → AdelicPair R R₀ → CF Γ R R₀ := by sorry
