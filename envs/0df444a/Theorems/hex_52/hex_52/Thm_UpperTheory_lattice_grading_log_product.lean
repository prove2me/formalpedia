-- Prove2me | Theorems.hex_52.hex_52.Thm_UpperTheory_lattice_grading_log_product
-- name    : UpperTheory.lattice_grading_log_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:44.275921+00:00
-- url     : https://prove2.me/theorems/52522eb3-5eb0-5ce7-b58b-bd480bf3d676
-- title:
--   Upper Theory: lattice grading log product
-- statement:
--   The Upper Theory construction uses the lattice grading log product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LatticeGradingLogProduct.lean#L79-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LatticeGradingLogProduct.lean#L79-L134

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDetStatement
import Definitions.hex_6d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticePrimeToPBasis
import Definitions.hex_75.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_IdealNormLogHeight
import Definitions.hex_94.hex_86.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeGradingLogProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
open UpperTheory.NormDeterminantRelation

theorem UpperTheory.lattice_grading_log_product :
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ) (L : Submodule (𝓞 K) (Fin g → K)), Full L → ∃ (c : K) (t : ℝ), c ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (j : K →+* ℂ_[p]), ∑ k, lnGrP p j L k = -(t * Real.log ‖j c‖) := by sorry
