-- Prove2me | Theorems.hex_4f.hex_c4.Thm_GlobalTheory_NbVec_conj_notMem
-- name    : GlobalTheory.NbVec.conj_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:11:25.147152+00:00
-- url     : https://prove2.me/theorems/4fc4c5aa-aa8e-4270-97e1-2d20bffa772c
-- title:
--   Nb Vec: conj not Mem
-- statement:
--   The Nb Vec construction uses the conj not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L130-L131

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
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

theorem GlobalTheory.NbVec.conj_notMem {D : D7} {P : Ideal (𝓞 D.host.E)} (hσ : ∀ a ∈ P, sgO D a ∈ P) {c : 𝓞 D.host.E} (hc : c ∉ P) :
    sgO D c ∉ P := by sorry
