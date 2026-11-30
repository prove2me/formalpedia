-- Prove2me | Theorems.hex_8d.hex_03.Thm_GlobalTheory_TypeLeaf_continuous_charpoly_coeff_of_matrix
-- name    : GlobalTheory.TypeLeaf.continuous_charpoly_coeff_of_matrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:43:05.827461+00:00
-- url     : https://prove2.me/theorems/8d037803-3b37-5dc5-a199-635b518b7b2c
-- title:
--   Type Leaf: continuous charpoly coeff of matrix
-- statement:
--   The Type Leaf construction uses the continuous charpoly coeff of matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCharpolyCoeffOfMatrix.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCharpolyCoeffOfMatrix.lean#L8-L22

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TypeLeaf

theorem GlobalTheory.TypeLeaf.continuous_charpoly_coeff_of_matrix {K : Type} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] (n i : ℕ) :
    Continuous fun M : Matrix (Fin n) (Fin n) K => M.charpoly.coeff i := by sorry
