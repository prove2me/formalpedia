-- Prove2me | Theorems.hex_6d.hex_87.Thm_GlobalTheory_PlaceConjQ_mem_Dec_smul_iff
-- name    : GlobalTheory.PlaceConjQ.mem_Dec_smul_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:04.556184+00:00
-- url     : https://prove2.me/theorems/6d878ad1-466f-5109-9ce2-cc412c04fc9a
-- title:
--   Place Conj Q: mem Dec smul iff
-- statement:
--   The Place Conj Q construction uses the mem Dec smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemIneSmulIff.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemIneSmulIff.lean#L38-L41

import Mathlib
import Definitions.hex_a2.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_HatTripleRepresentations_GradedDegreeZeroLocal
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_7c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIneSmulIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Pointwise
open GlobalTheory GlobalTheory.PlaceConjQ

theorem GlobalTheory.PlaceConjQ.mem_Dec_smul_iff {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (A : ValuationSubring Ω) (x σ : Formalism.ConjugateSelfDual.G F Ω) :
    σ ∈ Formalism.MainNotions.V.Lang.Dec (F := F) (x • A) ↔ x⁻¹ * σ * x ∈ Formalism.MainNotions.V.Lang.Dec (F := F) A := by sorry
