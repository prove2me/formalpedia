-- Prove2me | Theorems.hex_90.hex_60.Thm_GlobalTheory_CompanionTheory_LocDual_ExactAnn_mem_of_mk_mem_range
-- name    : GlobalTheory.CompanionTheory.LocDual.ExactAnn.mem_of_mk_mem_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:17:33.864134+00:00
-- url     : https://prove2.me/theorems/9060e694-40c8-4f55-bc38-7b8f0b45fd19
-- title:
--   Exact Ann: mem of mk mem range
-- statement:
--   The Exact Ann construction uses the mem of mk mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/MemOfMkMemRange.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/MemOfMkMemRange.lean#L69-L78

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.ExactAnn
variable {k : Type*} [Field k]
variable {E : Type*} [AddCommGroup E] [Module k E]

theorem GlobalTheory.CompanionTheory.LocDual.ExactAnn.mem_of_mk_mem_range {B S Z : Submodule k E} (hBS : B ≤ S) (h : S ≤ Z) (a : ↥Z)
    (ha : (Submodule.Quotient.mk a : ↥Z ⧸ B.comap Z.subtype) ∈ LinearMap.range (qIncl B h)) :
    (a : E) ∈ S := by sorry
