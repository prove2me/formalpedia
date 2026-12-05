-- Prove2me | Theorems.hex_b1.hex_50.Thm_GlobalTheory_HolRead_ExtKill_lie_conj_inv
-- name    : GlobalTheory.HolRead.ExtKill.lie_conj_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:11:58.041682+00:00
-- url     : https://prove2.me/theorems/b15078b3-f9cf-57bd-b72b-be50ea819c4d
-- title:
--   Ext Kill: lie conj inv
-- statement:
--   The Ext Kill construction uses the lie conj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtremalVectorAnnihilated.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtremalVectorAnnihilated.lean#L33-L39

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_c1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeMultiplicityMapValueEqStatement
import Definitions.hex_fc.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKTypeKilledCompactRootsStatement
import Definitions.hex_45.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypeKilledByNegativeNoncompactRootsStatement
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_3f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorAnnihilated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.ExtKill
variable {n : ℕ} {J P G : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.HolRead.ExtKill.lie_conj_inv (hP : IsUnit P) (hG : Pᴴ * J * P = G) {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ * J + J * X = 0) :
    (P⁻¹ * X * P)ᴴ * G + G * (P⁻¹ * X * P) = 0 := by sorry
