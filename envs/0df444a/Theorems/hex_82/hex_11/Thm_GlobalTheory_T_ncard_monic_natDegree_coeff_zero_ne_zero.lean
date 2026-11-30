-- Prove2me | Theorems.hex_82.hex_11.Thm_GlobalTheory_T_ncard_monic_natDegree_coeff_zero_ne_zero
-- name    : GlobalTheory.T.ncard_monic_natDegree_coeff_zero_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:35:30.424178+00:00
-- url     : https://prove2.me/theorems/82115b4d-52eb-555b-ad06-6cb02f2c0eae
-- title:
--   T: ncard monic nat Degree coeff zero ne zero
-- statement:
--   The T construction uses the ncard monic nat Degree coeff zero ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NcardMonicNatDegreeCoeffZeroNeZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NcardMonicNatDegreeCoeffZeroNeZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardMonicNatDegreeCoeffZeroNeZero
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_0c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardMonicNatDegreeCoeffZeroNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ncard_monic_natDegree_coeff_zero_ne_zero : ∀ (g : ℕ) [Fact g.Prime] (n : ℕ), 0 < n → Set.ncard {f : (ZMod g)[X] | f.Monic ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0} = g ^ n - g ^ (n - 1) ∧ Set.Finite {f : (ZMod g)[X] | f.Monic ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0} := by sorry
