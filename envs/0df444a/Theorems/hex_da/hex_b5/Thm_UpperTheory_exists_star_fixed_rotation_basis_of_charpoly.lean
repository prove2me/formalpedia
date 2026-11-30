-- Prove2me | Theorems.hex_da.hex_b5.Thm_UpperTheory_exists_star_fixed_rotation_basis_of_charpoly
-- name    : UpperTheory.exists_star_fixed_rotation_basis_of_charpoly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:24:45.10848+00:00
-- url     : https://prove2.me/theorems/dab5ad2f-44ff-5e3c-b806-7fce81d27b89
-- title:
--   Upper Theory: exists star fixed rotation basis of charpoly
-- statement:
--   The Upper Theory construction uses the exists star fixed rotation basis of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsStarFixedRotationBasisOfCharpoly.lean#L121-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsStarFixedRotationBasisOfCharpoly.lean#L121-L132

import Definitions.hex_a6.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIsUnitDetMulMapStarEqOfUnitary
import Definitions.hex_39.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedRotationBasisOfCharpoly
import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_83.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsStarFixedRotationBasisOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob Matrix

theorem UpperTheory.exists_star_fixed_rotation_basis_of_charpoly :
    ∀ (K : Type) [Field K] [CharZero K] (Δ τ : K), Δ ≠ 0 → τ ^ 2 - 4 ≠ 0 → ∀ B N : Matrix (Fin 3) (Fin 3) (Lsq K Δ),
        B * B.map star = 1 → N * B = B * N.map star →
        N.charpoly = (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C (algebraMap K (Lsq K Δ) τ) * Polynomial.X + 1) →
        ∃ e v : Fin 3 → Lsq K Δ, B *ᵥ star e = e ∧ B *ᵥ star v = v ∧ N *ᵥ e = e ∧
          N *ᵥ (N *ᵥ v) = algebraMap K (Lsq K Δ) τ • (N *ᵥ v) - v ∧ IsUnit (Matrix.of ![e, v, N *ᵥ v]).det := by sorry
