-- Prove2me | Theorems.hex_bb.hex_61.Thm_GlobalTheory_CharpolyFrobDense_CoeffCont_mul
-- name    : GlobalTheory.CharpolyFrobDense.CoeffCont.mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:19:44.859259+00:00
-- url     : https://prove2.me/theorems/bb611f22-0e5d-5c32-99fd-a288df4a09ed
-- title:
--   Coeff Cont: mul
-- statement:
--   The Coeff Cont construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyEqRankPartMul.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyEqRankPartMul.lean#L14-L19

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_70.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_NoLocalInvariants
import Definitions.hex_56.hex_3e.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalInvariantsOfColumns
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_81.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyEqRankPartMul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.CharpolyFrobDense

theorem GlobalTheory.CharpolyFrobDense.CoeffCont.mul {Γ K : Type} [TopologicalSpace Γ] [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] {F F' : Γ → K[X]} (h : CoeffCont F) (h' : CoeffCont F') :
    CoeffCont (F * F') := by sorry
