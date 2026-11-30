-- Prove2me | Theorems.hex_c3.hex_6c.Thm_GlobalTheory_Cmp_JumpDict_embOver_true
-- name    : GlobalTheory.Cmp.JumpDict.embOver_true
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:50:53.75268+00:00
-- url     : https://prove2.me/theorems/c36c0cbd-b32b-5d49-a2a9-f0bee9a0634c
-- title:
--   Jump Dict: emb Over true
-- statement:
--   The Jump Dict construction uses the emb Over true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EventuallyClosedOfDictClosed.lean#L198-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EventuallyClosedOfDictClosed.lean#L198-L200

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeightDictionaryLifting
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cmp GlobalTheory.Cmp.JumpDict
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.Cmp.SmallJumps
variable (D : D7)

theorem GlobalTheory.Cmp.JumpDict.embOver_true (ρ : D.what₂.Tau) :
    JumpDictionary.embOver D ρ true = (starRingEnd ℂ).comp (WeightDictionaryLifting.embOf D ρ) := by sorry
