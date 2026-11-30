-- Prove2me | Theorems.hex_92.hex_9f.Thm_UpperTheory_V_Lit_KT_finiteIndex_conjGL_rat
-- name    : UpperTheory.V.Lit.KT.finiteIndex_conjGL_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:44:11.801427+00:00
-- url     : https://prove2.me/theorems/929ffd9b-f92c-594e-85e2-210b1859e461
-- title:
--   KT: finite Index conj GL rat
-- statement:
--   The KT construction uses the finite Index conj GL rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/PetAdjQuot.lean#L204-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/PetAdjQuot.lean#L204-L208

import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolMap
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripIm
import Definitions.hex_0e.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_TailFin
import Definitions.hex_46.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdNull
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdCount
import Definitions.hex_1d.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolumeOpenPosUpperHalfPlane
import Definitions.hex_9e.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdjQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ENNReal
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.KT

theorem UpperTheory.V.Lit.KT.finiteIndex_conjGL_rat (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (g : GL (Fin 2) ℚ) :
    (conjGL H (g.map (Rat.castHom ℝ))).FiniteIndex := by sorry
