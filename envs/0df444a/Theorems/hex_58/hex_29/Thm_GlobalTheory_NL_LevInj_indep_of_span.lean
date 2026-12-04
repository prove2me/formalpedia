-- Prove2me | Theorems.hex_58.hex_29.Thm_GlobalTheory_NL_LevInj_indep_of_span
-- name    : GlobalTheory.NL.LevInj.indep_of_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:44:53.618178+00:00
-- url     : https://prove2.me/theorems/58290c41-8141-58e9-8dcb-806880b780de
-- title:
--   Lev Inj: indep of span
-- statement:
--   The Lev Inj construction uses the indep of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionBasisDivisibility.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionBasisDivisibility.lean#L88-L96

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LevInj
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.LevInj.indep_of_span {R H : Type} [CommRing R] [Nontrivial R] [AddCommGroup H] [Module R H] {r : ℕ}
    (u y : Fin r → H) (hy : LinearIndependent R y) (hm : ∀ a, y a ∈ Submodule.span R (Set.range u)) :
    LinearIndependent R u := by sorry
