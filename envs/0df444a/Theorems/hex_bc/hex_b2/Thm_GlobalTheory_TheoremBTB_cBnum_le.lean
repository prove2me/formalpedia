-- Prove2me | Theorems.hex_bc.hex_b2.Thm_GlobalTheory_TheoremBTB_cBnum_le
-- name    : GlobalTheory.TheoremBTB.cBnum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:48:42.030398+00:00
-- url     : https://prove2.me/theorems/bcb2535d-fd17-50bc-aa73-13dfbc49c19f
-- title:
--   Theorem BTB: c Bnum le
-- statement:
--   The Theorem BTB construction uses the c Bnum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeightsoundQdPlacesUniformConst.lean#L138-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeightsoundQdPlacesUniformConst.lean#L138-L188

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_d8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowAndBlockExponentOfEmbeddings
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_81.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankLeOfSubsetClosureRange
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicValNatFinrankKs
import Definitions.hex_55.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionOfLocalTheoremHypWStatement
import Definitions.hex_de.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeightsoundQdPlacesUniformConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TheoremBTB

theorem GlobalTheory.TheoremBTB.cBnum_le (l t n r : ℕ) (b : ℝ) (hl : 3 ≤ l) (ht : 1 ≤ t) (hn : 1 ≤ n) (hr : 1 ≤ r) (hb : 1 < b)
    (hL : 1 < Real.log b) :
    (GlobalTheory.HubLoc.cBnum l ⌊2 * b⌋₊ t (4 * n * (r + t)) : ℝ) ≤
      60 * (t : ℝ) * ((2 * n : ℕ) : ℝ) * ((r : ℝ) + (t : ℝ)) * Real.log b := by sorry
