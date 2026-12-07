-- Prove2me | Theorems.hex_d2.hex_97.Thm_UpperTheory_V_Cj_R_exAlgRep
-- name    : UpperTheory.V.Cj.R.exAlgRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:28:27.501239+00:00
-- url     : https://prove2.me/theorems/d2974965-8f3d-5cd0-a668-d929e79b6ade
-- title:
--   R: ex Alg Rep
-- statement:
--   The R construction uses the ex Alg Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/ExAlgRepCusp.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/ExAlgRepCusp.lean#L48-L56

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

theorem UpperTheory.V.Cj.R.exAlgRep : ExAlgRep := by sorry
