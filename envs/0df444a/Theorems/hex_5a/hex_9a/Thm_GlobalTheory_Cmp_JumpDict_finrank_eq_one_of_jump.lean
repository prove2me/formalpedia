-- Prove2me | Theorems.hex_5a.hex_9a.Thm_GlobalTheory_Cmp_JumpDict_finrank_eq_one_of_jump
-- name    : GlobalTheory.Cmp.JumpDict.finrank_eq_one_of_jump
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:19:54.38071+00:00
-- url     : https://prove2.me/theorems/5a9ab491-6254-564f-a728-701e21efceb1
-- title:
--   Jump Dict: finrank eq one of jump
-- statement:
--   The Jump Dict construction uses the finrank eq one of jump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EventuallyClosedOfDictClosed.lean#L91-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EventuallyClosedOfDictClosed.lean#L91-L122

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeightDictionaryLifting
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le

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

theorem GlobalTheory.Cmp.JumpDict.finrank_eq_one_of_jump {L M : Type} [Field L] [AddCommGroup M] [Module L M] (F : ℤ → Submodule L M)
    (U : Submodule L M) [FiniteDimensional L U] (le : ∀ a, F a ≤ U) (anti : ∀ a, F (a + 1) ≤ F a)
    (exh : ∀ x ∈ U, ∃ a, x ∈ F a) (sep : ∀ x, (∀ a, x ∈ F a) → x = 0) (a₀ : ℤ)
    (h : ∀ a, (finrank L (F a) : ℤ) - finrank L (F (a + 1)) = if a = a₀ then 1 else 0) :
    finrank L U = 1 := by sorry
