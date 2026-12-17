-- Prove2me | Theorems.hex_73.hex_0b.Thm_GlobalTheory_T_conjGenerators_mem_framePrimes_trueColumns
-- name    : GlobalTheory.T.conjGenerators_mem_framePrimes_trueColumns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:26:55.302761+00:00
-- url     : https://prove2.me/theorems/730b118e-4360-57c6-a81e-0bb6cf93be31
-- title:
--   T: conj Generators mem frame Primes true Columns
-- statement:
--   The T construction uses the conj Generators mem frame Primes true Columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjGeneratorsMemFramePrimesTrueColumnsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjGeneratorsMemFramePrimesTrueColumnsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_8a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjGeneratorsMemFramePrimesTrueColumns
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldTies
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LargeFor
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjGeneratorsMemFramePrimesTrueColumnsStatement
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.AtMember
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjGenerators_mem_framePrimes_trueColumns : ∀ (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : Bl.ColW B f T) (Z : w.Lt) (t : Bl.ColT w Z), HalfAt (Formalism.L2.Herm.toErrXS t.full.1) (Fr.at (w.st Z) f) := by sorry
