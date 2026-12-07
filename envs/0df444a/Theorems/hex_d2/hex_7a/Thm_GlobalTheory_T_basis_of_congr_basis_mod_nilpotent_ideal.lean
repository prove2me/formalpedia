-- Prove2me | Theorems.hex_d2.hex_7a.Thm_GlobalTheory_T_basis_of_congr_basis_mod_nilpotent_ideal
-- name    : GlobalTheory.T.basis_of_congr_basis_mod_nilpotent_ideal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:01:44.84985+00:00
-- url     : https://prove2.me/theorems/d27aea7b-dde5-5aa1-aa75-0b6f137fdfb5
-- title:
--   T: basis of congr basis mod nilpotent ideal
-- statement:
--   The T construction uses the basis of congr basis mod nilpotent ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BasisOfCongrBasisModNilpotentIdealStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BasisOfCongrBasisModNilpotentIdealStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisOfCongrBasisModNilpotentIdeal
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_e6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisOfCongrBasisModNilpotentIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.basis_of_congr_basis_mod_nilpotent_ideal : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (ι : Type) (b b' : ι → M) (I : Ideal R) (n : ℕ), I ^ n = ⊥ → LinearIndependent R b → Submodule.span R (Set.range b) = ⊤ → (∀ k, b' k - b k ∈ I • (⊤ : Submodule R M)) → LinearIndependent R b' ∧ Submodule.span R (Set.range b') = ⊤ := by sorry
