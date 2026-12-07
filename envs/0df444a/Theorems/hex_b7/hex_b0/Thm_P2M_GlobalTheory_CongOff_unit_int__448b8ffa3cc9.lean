-- Prove2me | Theorems.hex_b7.hex_b0.Thm_P2M_GlobalTheory_CongOff_unit_int__448b8ffa3cc9
-- name    : P2M_GlobalTheory_CongOff_unit_int__448b8ffa3cc9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:31:50.382148+00:00
-- url     : https://prove2.me/theorems/b7b01409-62de-5fa0-acbf-69756d67125f
-- title:
--   P2 M Global Theory Cong Off unit int  448b8ffa3cc9: P2 M Global Theory Cong Off unit int  448b8ffa3cc9
-- statement:
--   The P2 M Global Theory Cong Off unit int  448b8ffa3cc9 construction uses the P2 M Global Theory Cong Off unit int  448b8ffa3cc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinitePointMemCongruenceSubgroupOffPlaces.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinitePointMemCongruenceSubgroupOffPlaces.lean#L55-L63

import Definitions.hex_a6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabOfMemCongLev
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePointMemCongruenceSubgroupOffPlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows GlobalTheory.CoreOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CongOff
open Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem P2M_GlobalTheory_CongOff_unit_int__448b8ffa3cc9 {v : HeightOneSpectrum (𝓞 F)} {X : 𝓞 F} (hX : X ∉ v.asIdeal) :
    (algebraMap F (v.adicCompletion F) (X : F))⁻¹ ∈ v.adicCompletionIntegers F ∧
    algebraMap F (v.adicCompletion F) (X : F) ≠ 0 := by sorry

alias «GlobalTheory».«CongOff».«unit_int'» := P2M_GlobalTheory_CongOff_unit_int__448b8ffa3cc9
