-- Prove2me | Theorems.hex_5c.hex_9d.Thm_GlobalTheory_LiftScalarL_tprod_split
-- name    : GlobalTheory.LiftScalarL.tprod_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:45:03.161578+00:00
-- url     : https://prove2.me/theorems/5c9db390-ad51-5405-8be5-65fc6c1b5ca0
-- title:
--   Lift Scalar L: tprod split
-- statement:
--   The Lift Scalar L construction uses the tprod split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralTsumOfFactor.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralTsumOfFactor.lean#L22-L32

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyDefiniteMass
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockNormMinorProductDeltaAtEmbeddingPosStatement
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.LiftScalarL.tprod_split {α κ : Type} (g : α → κ → ℝ) (hm : ∀ p : α → Prop, Multipliable fun a : {v // p v} × κ => g a.1.1 a.2)
    (S : Finset α) : (∏' a : {v // v ∉ S} × κ, g a.1.1 a.2) * ∏' a : {v // v ∈ S} × κ, g a.1.1 a.2 =
      ∏' a : {v // v ∉ (∅ : Finset α)} × κ, g a.1.1 a.2 := by sorry
