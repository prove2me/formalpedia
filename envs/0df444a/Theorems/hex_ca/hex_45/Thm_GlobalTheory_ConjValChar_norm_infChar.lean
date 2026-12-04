-- Prove2me | Theorems.hex_ca.hex_45.Thm_GlobalTheory_ConjValChar_norm_infChar
-- name    : GlobalTheory.ConjValChar.norm_infChar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:43:43.820767+00:00
-- url     : https://prove2.me/theorems/ca45ffb9-9264-52f0-87a6-502db36f883a
-- title:
--   Conj Val Char: norm inf Char
-- statement:
--   The Conj Val Char construction uses the norm inf Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjugateCmValueCharacterPermutedWeight.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjugateCmValueCharacterPermutedWeight.lean#L43-L47

import Mathlib
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_67.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnits
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_d2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharFiniteOrderUnitIdele
import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_65.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjugateCmValueCharacterPermutedWeight
import Theorems.hex_b1.hex_c4.Thm_GlobalTheory_NormSum_UnramHecke_norm_infChar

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
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]

theorem GlobalTheory.ConjValChar.norm_infChar (φ : I → E →+* ℂ) (n : I → ℤ) (a : Ideles E) : ‖((infChar φ n a : ℂˣ) : ℂ)‖ = 1 := by sorry
