-- Prove2me | Theorems.hex_5c.hex_f0.Thm_Formalism_L2_PT_eSer_eq_hasLabel
-- name    : Formalism.L2.PT.eSer_eq_hasLabel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:11.961691+00:00
-- url     : https://prove2.me/theorems/5cf0c9e5-9d97-5f40-b585-f080c7d3926e
-- title:
--   PT: e Ser eq has Label
-- statement:
--   The PT construction uses the e Ser eq has Label property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L289-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L289-L294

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
variable {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} {O : LabelMap (ZMod g) C} {L : LzData g}
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}

theorem Formalism.L2.PT.eSer_eq_hasLabel (T : Formalism.L2.NormalizedTypesCompatibility D jE) (P : Pend D) (k : Fin 2)
    [Fact (D.host.g k).Prime] (t : LzTieC (T.O k) (P.lz k)) (f : (ZMod (D.host.g k))[X]) :
    D.ntypes.eSer k f =
      ∑ τ : (P.lz k).Irr D.R.r, (open Classical in if HasLabelO (T.O k) (t.rep τ) f then zIdem (t.rep τ) else 0) := by sorry
