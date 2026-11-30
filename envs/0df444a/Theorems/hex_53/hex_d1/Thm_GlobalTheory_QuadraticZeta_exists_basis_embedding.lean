-- Prove2me | Theorems.hex_53.hex_d1.Thm_GlobalTheory_QuadraticZeta_exists_basis_embedding
-- name    : GlobalTheory.QuadraticZeta.exists_basis_embedding
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T18:04:33.3502+00:00
-- url     : https://prove2.me/theorems/53d1849a-c512-40be-911f-2dcbad7f42c9
-- title:
--   Quadratic Zeta: exists basis embedding
-- statement:
--   The Quadratic Zeta construction uses the exists basis embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsBasisEmbedding.lean#L12-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsBasisEmbedding.lean#L12-L34

import Mathlib
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_c3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsBasisEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module FractionalIdeal
open scoped nonZeroDivisors UpperHalfPlane ComplexConjugate
open GlobalTheory GlobalTheory.QuadraticZeta
variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

theorem GlobalTheory.QuadraticZeta.exists_basis_embedding (h2 : finrank ℚ K = 2) (hD : discr K = -d) (σ : K →+* ℂ) :
    ∃ (b : Basis (Fin 2) ℤ (𝓞 K)) (t : ℤ), b 0 = 1 ∧ 2 * (σ (b 1)).re = t ∧
      4 * (σ (b 1)).im ^ 2 = d := by sorry
