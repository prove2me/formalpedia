-- Prove2me | Theorems.hex_54.hex_3f.Thm_Formalism_L2_PT_hasLabelO_of_repIso
-- name    : Formalism.L2.PT.hasLabelO_of_repIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:37:32.662898+00:00
-- url     : https://prove2.me/theorems/543ff90f-2576-4d42-b7ec-4da451873ea7
-- title:
--   PT: has Label O of rep Iso
-- statement:
--   The PT construction uses the has Label O of rep Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L174-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L174-L177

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
variable {Γ : Type} [Group Γ] [Fintype Γ]
variable {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} {O : LabelMap (ZMod g) C} {L : LzData g}

theorem Formalism.L2.PT.hasLabelO_of_repIso {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : FDRep ℂ (GL ι (ZMod g))}
    {f : (ZMod g)[X]} (h : HasLabelO O τ f) (e : RepIso τ.ρ τ'.ρ) : HasLabelO O τ' f := by sorry
