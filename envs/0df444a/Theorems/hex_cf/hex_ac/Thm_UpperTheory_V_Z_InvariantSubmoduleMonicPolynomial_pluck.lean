-- Prove2me | Theorems.hex_cf.hex_ac.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_pluck
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.pluck
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:43:00.534124+00:00
-- url     : https://prove2.me/theorems/cfac40d3-f2b2-5af7-b32a-c66798c87d59
-- title:
--   Invariant Submodule Monic Polynomial: pluck
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the pluck property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosedKernelMinors/PluckOne.lean#L45-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosedKernelMinors/PluckOne.lean#L45-L96

import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Definitions.hex_45.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_PluckOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.pluck :
    ∀ {F : Type} [Field F] (γ γ' : GL (Fin (2 + 2)) F),
      (∃ c : Fin 2 → Fin (2 + 2), Function.Injective c ∧ ((γ : Matrix (Fin (2 + 2)) (Fin (2 + 2)) F).submatrix (Fin.natAdd 2) c).det ≠ 0) ∧
      ∀ a : F, (∀ c : Fin 2 → Fin (2 + 2), ((γ : Matrix (Fin (2 + 2)) (Fin (2 + 2)) F).submatrix (Fin.natAdd 2) c).det =
          a * ((γ' : Matrix (Fin (2 + 2)) (Fin (2 + 2)) F).submatrix (Fin.natAdd 2) c).det) →
        ∀ i j : Fin (2 + 2), 2 ≤ (i : ℕ) → (j : ℕ) < 2 → ((γ * γ'⁻¹ : GL (Fin (2 + 2)) F) : Matrix (Fin (2 + 2)) (Fin (2 + 2)) F) i j = 0 := by sorry
