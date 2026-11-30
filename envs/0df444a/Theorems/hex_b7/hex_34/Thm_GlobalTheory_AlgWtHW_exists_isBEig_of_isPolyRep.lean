-- Prove2me | Theorems.hex_b7.hex_34.Thm_GlobalTheory_AlgWtHW_exists_isBEig_of_isPolyRep
-- name    : GlobalTheory.AlgWtHW.exists_isBEig_of_isPolyRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:48:19.904432+00:00
-- url     : https://prove2.me/theorems/b7340211-be1c-450e-881c-960a807fb0d2
-- title:
--   Alg Wt HW: exists is BEig of is Poly Rep
-- statement:
--   The Alg Wt HW construction uses the exists is BEig of is Poly Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBorelEigenvectorOfPolynomialRepGLComplex.lean#L13-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBorelEigenvectorOfPolynomialRepGLComplex.lean#L13-L44

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_16.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorusWeightOfPolyRepGLComplexStatement
import Definitions.hex_08.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorusWeightMaximizingWeightedSumStatement
import Definitions.hex_f3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransvectionWeightVecExpansionStatement
import Definitions.hex_e3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitriangularInductionTransvectionStatement
import Definitions.hex_f9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GLUpperTriangularEqDiagonalMulUnitriangularStatement
import Definitions.hex_fe.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBorelEigenvectorOfPolynomialRepGLComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW

theorem GlobalTheory.AlgWtHW.exists_isBEig_of_isPolyRep :
    ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ),
      IsPolyRep Φ → ∃ (v : ι → ℂ) (lam : Fin n → ℤ), IsBEig Φ v lam := by sorry
