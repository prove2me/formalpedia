-- Prove2me | Theorems.hex_bd.hex_d2.Thm_GlobalTheory_T_rat_mem_ratZariskiClosurePoints
-- name    : GlobalTheory.T.rat_mem_ratZariskiClosurePoints
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:54:39.603666+00:00
-- url     : https://prove2.me/theorems/bdd24e52-b25d-5823-b214-2b1952877b3c
-- title:
--   T: rat mem rat Zariski Closure Points
-- statement:
--   The T construction uses the rat mem rat Zariski Closure Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatMemRatZariskiClosurePointsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatMemRatZariskiClosurePointsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_88.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatMemRatZariskiClosurePoints
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ca.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatMemRatZariskiClosurePointsStatement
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

theorem GlobalTheory.T.rat_mem_ratZariskiClosurePoints : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), (∀ γ : Matrix ι ι ℚ, γ.map (algebraMap ℚ ℂ) ∈ Γ → γ ∈ pts Γ ℚ) ∧ ∀ (R : Type) [CommRing R] [Algebra ℚ R], ∀ γ ∈ pts Γ ℚ, γ.map (algebraMap ℚ R) ∈ pts Γ R := by sorry
