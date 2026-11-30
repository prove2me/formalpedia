-- Prove2me | Theorems.hex_a3.hex_ab.Thm_GlobalTheory_HeightsClauseCompare_letterMax_eq
-- name    : GlobalTheory.HeightsClauseCompare.letterMax_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:41:59.554218+00:00
-- url     : https://prove2.me/theorems/a3abdd1d-766b-5792-81cb-96f87dfd4877
-- title:
--   Heights Clause Compare: letter Max eq
-- statement:
--   The Heights Clause Compare construction uses the letter Max eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapLocRing.lean#L288-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapLocRing.lean#L288-L292

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_a8.hex_fd.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LocalRingStructure
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LetterSandwichOfFrobMatrices
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CriterionWithoutRoot
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapLocRing
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_WachLettersCompare_Q_pow_smul_cancel
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_WachLettersCompare_letE_mul_self
import Theorems.hex_36.hex_07.Thm_GlobalTheory_WachLettersCompare_letE_smul_mem
import Theorems.hex_04.hex_52.Thm_GlobalTheory_WachLettersCompare_mem_Nl_iff
import Theorems.hex_07.hex_72.Thm_GlobalTheory_WachLettersCompare_neZero_letters
import Theorems.hex_ba.hex_3e.Thm_P2M_GlobalTheory_WachLettersCompare__D_smulA_1d6e3a28cb08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightsClauseCompare
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.LocalRingStructure
open GlobalTheory.WachLettersCompare (mem_Nl_iff letE_smul_mem φD_smulA neZero_letters Q_pow_smul_cancel
  letE_mul_self)

theorem GlobalTheory.HeightsClauseCompare.letterMax_eq {l : ℕ} [Fact l.Prime] (K : FinExt l)
    (m : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ℕ) : letterMax K m = mx m := by sorry
