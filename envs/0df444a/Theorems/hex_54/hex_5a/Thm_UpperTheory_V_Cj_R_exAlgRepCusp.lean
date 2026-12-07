-- Prove2me | Theorems.hex_54.hex_5a.Thm_UpperTheory_V_Cj_R_exAlgRepCusp
-- name    : UpperTheory.V.Cj.R.exAlgRepCusp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:28:21.53491+00:00
-- url     : https://prove2.me/theorems/545a1e59-2362-50b6-adb3-12dc41d28e10
-- title:
--   R: ex Alg Rep Cusp
-- statement:
--   The R construction uses the ex Alg Rep Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/ExAlgRepCusp.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/ExAlgRepCusp.lean#L58-L62

import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_MapInfChar
import Definitions.hex_d0.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_ExistsAlgRepQdetEqSmulOneOfIsReg
import Definitions.hex_0f.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_WindowLinearEntryEstimate
import Definitions.hex_b1.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_WindowIntegerGapBound
import Definitions.hex_a6.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_ExistsScalar
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_27.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_ExAlgRepCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.WeylC UpperTheory.V.Af
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.R

theorem UpperTheory.V.Cj.R.exAlgRepCusp : ExAlgRepCusp := by sorry
