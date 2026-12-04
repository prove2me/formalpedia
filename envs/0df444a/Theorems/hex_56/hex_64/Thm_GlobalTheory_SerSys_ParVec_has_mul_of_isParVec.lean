-- Prove2me | Theorems.hex_56.hex_64.Thm_GlobalTheory_SerSys_ParVec_has_mul_of_isParVec
-- name    : GlobalTheory.SerSys.ParVec.has_mul_of_isParVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:54.50185+00:00
-- url     : https://prove2.me/theorems/56641507-be20-59a7-835c-c87c06e3f586
-- title:
--   Par Vec: has mul of is Par Vec
-- statement:
--   The Par Vec construction uses the has mul of is Par Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSeriesVectorMulOfParahoricBlockCharVector.lean#L41-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSeriesVectorMulOfParahoricBlockCharVector.lean#L41-L110

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqOfOpposite
import Definitions.hex_8d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSeriesVectorMulOfParahoricBlockCharVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.ParVec
open GlobalTheory.GLq.Opp GlobalTheory.SerSys.Opp MonoidAlgebra

theorem GlobalTheory.SerSys.ParVec.has_mul_of_isParVec : ∀ (g : ℕ) [Fact g.Prime] (S : Sys g) (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) ℚ_[g]) V) (a b : ℕ) (χ : (ZMod g)ˣ →* ℂˣ) (h f : (ZMod g)[X]) (v : V), n = a + b → CharIn S χ b h → IsParVec π a b χ v → actTop π a b (S.e a f) v ≠ 0 → Has S π (f * h) := by sorry
