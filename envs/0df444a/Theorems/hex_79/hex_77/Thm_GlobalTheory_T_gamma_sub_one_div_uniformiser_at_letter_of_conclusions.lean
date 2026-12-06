-- Prove2me | Theorems.hex_79.hex_77.Thm_GlobalTheory_T_gamma_sub_one_div_uniformiser_at_letter_of_conclusions
-- name    : GlobalTheory.T.gamma_sub_one_div_uniformiser_at_letter_of_conclusions
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:31:34.165703+00:00
-- url     : https://prove2.me/theorems/797760bb-3dd8-5339-890d-93262e269667
-- title:
--   T: gamma sub one div uniformiser at letter of conclusions
-- statement:
--   The T construction uses the gamma sub one div uniformiser at letter of conclusions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaSubOneDivUniformiserAtLetterOfConclusionsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaSubOneDivUniformiserAtLetterOfConclusionsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaSubOneDivUniformiserAtLetterOfConclusions
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SemisimpleLetterIffForallMem
import Definitions.hex_ae.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaSubOneDivUniformiserAtLetterOfConclusionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gamma_sub_one_div_uniformiser_at_letter_of_conclusions : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), Formalism.MainNotions.DeltaInvariantLattices.DeltaInvariantNormBound D HW F Cm → Formalism.MainNotions.RamifiedCoefficientChains.adm18 D HW F := by sorry
