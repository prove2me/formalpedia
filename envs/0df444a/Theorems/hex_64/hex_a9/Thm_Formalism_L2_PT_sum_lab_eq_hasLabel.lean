-- Prove2me | Theorems.hex_64.hex_a9.Thm_Formalism_L2_PT_sum_lab_eq_hasLabel
-- name    : Formalism.L2.PT.sum_lab_eq_hasLabel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:34.392323+00:00
-- url     : https://prove2.me/theorems/64a942d0-6a5d-5285-a1f3-a70bb5f830c1
-- title:
--   PT: sum lab eq has Label
-- statement:
--   The PT construction uses the sum lab eq has Label property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L238-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L238-L248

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

theorem Formalism.L2.PT.sum_lab_eq_hasLabel (t : LzTieC O L) (hL : HCLabelO O) {r : ℕ} (hr : 1 ≤ r)
    (f : (ZMod g)[X]) :
    (∑ τ : L.Irr r, if L.lab τ = f then L.idem τ else 0) =
      ∑ τ : L.Irr r, (open Classical in if HasLabelO O (t.rep τ) f then zIdem (t.rep τ) else 0) := by sorry
