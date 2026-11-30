-- Prove2me | Theorems.hex_9b.hex_bf.Thm_GlobalTheory_NbVec_int_of_mul
-- name    : GlobalTheory.NbVec.int_of_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:43:10.842797+00:00
-- url     : https://prove2.me/theorems/9bbf32e7-2384-40ee-a089-53a5513ff837
-- title:
--   Nb Vec: int of mul
-- statement:
--   The Nb Vec construction uses the int of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L14-L23

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NbVec
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.NbVec.int_of_mul {P : Ideal (𝓞 K)} (hP : P.IsMaximal) {θ : K}
    (h : ∀ p ∈ P, (p : K) * θ ∈ (algebraMap (𝓞 K) K).range) {r : 𝓞 K} (hr : r ∉ P)
    (hrθ : (r : K) * θ ∈ (algebraMap (𝓞 K) K).range) : θ ∈ (algebraMap (𝓞 K) K).range := by sorry
