-- Prove2me | Theorems.hex_63.hex_38.Thm_GlobalTheory_NbVec_exists_u
-- name    : GlobalTheory.NbVec.exists_u
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:55:46.611047+00:00
-- url     : https://prove2.me/theorems/6338400e-da0a-5e77-a1bb-d7334bc992a9
-- title:
--   Nb Vec: exists u
-- statement:
--   The Nb Vec construction uses the exists u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L139-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L139-L175

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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

theorem GlobalTheory.NbVec.exists_u {D : D7} {P : Ideal (𝓞 D.host.E)} (hP : P.IsMaximal) (hP0 : P ≠ ⊥) (hσ : ∀ a ∈ P, sgO D a ∈ P)
    {w : 𝓞 D.host.E} (hw : w - sgO D w ∉ P) {θ : D.host.E}
    (h : ∀ p ∈ P, IntE D ((p : D.host.E) * θ)) (hθ : ¬ IntE D θ) :
    ∃ u : 𝓞 D.host.E, ¬ IntE D ((u : D.host.E) * θ) ∧
      IntE D ((u : D.host.E) * θ + D.host.conj ((u : D.host.E) * θ)) := by sorry
