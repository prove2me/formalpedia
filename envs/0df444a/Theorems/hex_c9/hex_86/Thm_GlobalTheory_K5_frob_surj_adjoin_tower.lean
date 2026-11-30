-- Prove2me | Theorems.hex_c9.hex_86.Thm_GlobalTheory_K5_frob_surj_adjoin_tower
-- name    : GlobalTheory.K5.frob_surj_adjoin_tower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:52:07.485831+00:00
-- url     : https://prove2.me/theorems/c986f905-ffd7-5983-beec-b72957a64a19
-- title:
--   K5: frob surj adjoin tower
-- statement:
--   The K5 construction uses the frob surj adjoin tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusSurjectiveModPrimeCyclotomicKummerTower.lean#L52-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusSurjectiveModPrimeCyclotomicKummerTower.lean#L52-L81

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_68.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PAdicCompletionLaurentEqSumPthPowersModPStatement
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusSurjectiveModPrimeCyclotomicKummerTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.frob_surj_adjoin_tower : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω]
    (T : Tower p Ω), ∀ x ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq),
      ∃ y ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq),
      ∃ z ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), x = y ^ p + (p : Ω) * z := by sorry
