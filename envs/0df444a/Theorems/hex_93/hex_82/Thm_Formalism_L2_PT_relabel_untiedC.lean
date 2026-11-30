-- Prove2me | Theorems.hex_93.hex_82.Thm_Formalism_L2_PT_relabel_untiedC
-- name    : Formalism.L2.PT.relabel_untiedC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:16.40271+00:00
-- url     : https://prove2.me/theorems/93825a21-c160-5f1c-8877-926cde96969a
-- title:
--   PT: relabel untied C
-- statement:
--   The PT construction uses the relabel untied C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L311-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L311-L314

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
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES

theorem Formalism.L2.PT.relabel_untiedC {g : ℕ} [Fact g.Prime] (h2 : (2 : ZMod g) ≠ 0) (L : LzData g) {C : LabelConv (ZMod g)}
    (O : LabelMap (ZMod g) C) (hL : HCLabelO O) (hM : LabelMulO O)
    (hT : TranspO O) (hD : HCDisjointO O) : IsEmpty (LzTieC O (relabel h2 L)) := by sorry
