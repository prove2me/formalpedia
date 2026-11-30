-- Prove2me | Theorems.hex_49.hex_f7.Thm_GlobalTheory_T_descend_blockDiagPart_ratPoly_of_fibre_const
-- name    : GlobalTheory.T.descend_blockDiagPart_ratPoly_of_fibre_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:21:23.937135+00:00
-- url     : https://prove2.me/theorems/49f7d063-fccc-5d7a-b7ea-ac10cfcd099e
-- title:
--   T: descend block Diag Part rat Poly of fibre const
-- statement:
--   The T construction uses the descend block Diag Part rat Poly of fibre const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/DescendBlockDiagPartRatPolyOfFibreConstStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/DescendBlockDiagPartRatPolyOfFibreConstStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DescendBlockDiagPartRatPolyOfFibreConst
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_2e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DescendBlockDiagPartRatPolyOfFibreConstStatement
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

theorem GlobalTheory.T.descend_blockDiagPart_ratPoly_of_fibre_const : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ), IsQGroup Γ → e * e = e → (∀ g ∈ Γ, (1 - e.map (algebraMap ℚ ℂ)) * g * e.map (algebraMap ℚ ℂ) = 0) → ∀ f : MvPolynomial (ι × ι) ℚ, (∀ x ∈ Γ, ∀ x' ∈ Γ, blk e x = blk e x' → ev f x = ev f x') → ∃ b : MvPolynomial (ι × ι) ℚ, ∀ x ∈ Γ, ev f x = ev b (blk e x) := by sorry
