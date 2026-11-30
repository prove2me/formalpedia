-- Prove2me | Theorems.hex_48.hex_f7.Thm_GlobalTheory_T_hasFiniteAdelicDoubleCosets_of_blockDiagPart_image
-- name    : GlobalTheory.T.hasFiniteAdelicDoubleCosets_of_blockDiagPart_image
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:38:02.854603+00:00
-- url     : https://prove2.me/theorems/48f7d727-148c-58be-b3f0-01855a1088b0
-- title:
--   T: has Finite Adelic Double Cosets of block Diag Part image
-- statement:
--   The T construction uses the has Finite Adelic Double Cosets of block Diag Part image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasFiniteAdelicDoubleCosetsOfBlockDiagPartImageStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasFiniteAdelicDoubleCosetsOfBlockDiagPartImageStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasFiniteAdelicDoubleCosetsOfBlockDiagPartImage
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_67.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasFiniteAdelicDoubleCosetsOfBlockDiagPartImageStatement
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

theorem GlobalTheory.T.hasFiniteAdelicDoubleCosets_of_blockDiagPart_image : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ) (R : Type) [CommRing R] [Algebra ℚ R] (R₀ : Subring R), IsQGroup Γ → e * e = e → (∀ g ∈ Γ, (1 - e.map (algebraMap ℚ ℂ)) * g * e.map (algebraMap ℚ ℂ) = 0) → AdelicPair R R₀ → CF (blk e '' Γ) R R₀ → CF Γ R R₀ := by sorry
