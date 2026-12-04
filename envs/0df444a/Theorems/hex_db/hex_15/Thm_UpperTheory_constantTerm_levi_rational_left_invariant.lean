-- Prove2me | Theorems.hex_db.hex_15.Thm_UpperTheory_constantTerm_levi_rational_left_invariant
-- name    : UpperTheory.constantTerm_levi_rational_left_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:52:50.213674+00:00
-- url     : https://prove2.me/theorems/db15d5f3-c418-5499-8504-a796dd02f90c
-- title:
--   Upper Theory: constant Term levi rational left invariant
-- statement:
--   The Upper Theory construction uses the constant Term levi rational left invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ConstantTermLeviRationalLeftInvariant.lean#L15-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ConstantTermLeviRationalLeftInvariant.lean#L15-L100

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_22.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockDiagConjUnipotentLinear
import Definitions.hex_f5.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IntegralUnipFundamentalDomainCompLatticePreservi
import Definitions.hex_b0.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermLeviRationalLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

theorem UpperTheory.constantTerm_levi_rational_left_invariant :
    ∀ (K : Type) [Field K] [NumberField K] (r s : ℕ) (φ : AdelicGLn.AdelicGL K (r + s) → ℂ), IsLeftInvariant φ → ∀ (γ₁ : GL (Fin r) K) (γ₂ : GL (Fin s) K) g, constantTerm r φ (AdelicGLn.diagonal K (r + s) (blk γ₁ γ₂) * g) = constantTerm r φ g := by sorry
