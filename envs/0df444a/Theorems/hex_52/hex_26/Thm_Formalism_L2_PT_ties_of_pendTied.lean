-- Prove2me | Theorems.hex_52.hex_26.Thm_Formalism_L2_PT_ties_of_pendTied
-- name    : Formalism.L2.PT.ties_of_pendTied
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:12.491026+00:00
-- url     : https://prove2.me/theorems/5226f726-e308-5441-8855-a8512a8ce8c0
-- title:
--   PT: ties of pend Tied
-- statement:
--   The PT construction uses the ties of pend Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L221-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L221-L223

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}

theorem Formalism.L2.PT.ties_of_pendTied (T : Formalism.L2.NormalizedTypesCompatibility D jE) (P : Pend D)
    (h : PendingDataCompatible T P) : LzCompatibility P ∧ KtyTie P := by sorry
