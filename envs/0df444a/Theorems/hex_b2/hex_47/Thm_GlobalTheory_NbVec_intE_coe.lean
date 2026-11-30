-- Prove2me | Theorems.hex_b2.hex_47.Thm_GlobalTheory_NbVec_intE_coe
-- name    : GlobalTheory.NbVec.intE_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:43:45.925413+00:00
-- url     : https://prove2.me/theorems/b24747e4-bfe2-4d71-9c8a-34d2adf2b53e
-- title:
--   Nb Vec: int E coe
-- statement:
--   The Nb Vec construction uses the int E coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L128-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L128-L128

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

theorem GlobalTheory.NbVec.intE_coe (D : D7) (a : 𝓞 D.host.E) : IntE D (a : D.host.E) := by sorry
