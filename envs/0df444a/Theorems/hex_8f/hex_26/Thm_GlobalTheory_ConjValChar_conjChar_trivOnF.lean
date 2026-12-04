-- Prove2me | Theorems.hex_8f.hex_26.Thm_GlobalTheory_ConjValChar_conjChar_trivOnF
-- name    : GlobalTheory.ConjValChar.conjChar_trivOnF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:45:02.488914+00:00
-- url     : https://prove2.me/theorems/8f2696ea-a95a-5e7b-bf3b-201310f8b7c9
-- title:
--   Conj Val Char: conj Char triv On F
-- statement:
--   The Conj Val Char construction uses the conj Char triv On F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjugateCmValueCharacterPermutedWeight.lean#L335-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjugateCmValueCharacterPermutedWeight.lean#L335-L359

import Mathlib
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_67.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnits
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_d2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharFiniteOrderUnitIdele
import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_65.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjugateCmValueCharacterPermutedWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CMVal
open GlobalTheory GlobalTheory.ConjValChar
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CMVal
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
variable [IsCMField E] {φ : I → E →+* ℂ} {σ : ℂ ≃+* ℂ} {p : Equiv.Perm I} {hp : ∀ i x, σ (φ i x) = φ (p i) x}
  {χ : HChar E} {m : I → ℤ} {hχ : HasInf χ φ m}

theorem GlobalTheory.ConjValChar.conjChar_trivOnF (hT : TrivOnF χ) (hbij : Function.Bijective fun i => InfinitePlace.mk (φ i)) :
    TrivOnF (conjChar φ σ p hp χ m hχ) := by sorry
