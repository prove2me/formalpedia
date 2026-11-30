-- Prove2me | Theorems.hex_4a.hex_d6.Thm_GlobalTheory_Shin_ConjDesc_coordE_mulVec
-- name    : GlobalTheory.Shin.ConjDesc.coordE_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:56:03.605568+00:00
-- url     : https://prove2.me/theorems/4ad67810-8292-4fee-bd23-e645c93d66fd
-- title:
--   Conj Desc: coord E mul Vec
-- statement:
--   The Conj Desc construction uses the coord E mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConjOfIsConjGlFieldExtensionInclusion.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConjOfIsConjGlFieldExtensionInclusion.lean#L44-L50

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjOfIsConjGlFieldExtensionInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.ConjDesc
noncomputable section

theorem GlobalTheory.Shin.ConjDesc.coordE_mulVec {F F' : Type} [Field F] [Field F'] [Algebra F F'] {l : ℕ} (b : Module.Basis (Fin l) F F') (n : ℕ)
    (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F') :
    coordE b n (Matrix.mulVec (A.map (algebraMap F F')) v) = fun k => Matrix.mulVec A (coordE b n v k) := by sorry
