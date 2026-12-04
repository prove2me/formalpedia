-- Prove2me | Theorems.hex_81.hex_4e.Thm_GlobalTheory_LevelRed_exists_levelRed
-- name    : GlobalTheory.LevelRed.exists_levelRed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:54:33.271611+00:00
-- url     : https://prove2.me/theorems/814e45c0-e252-50ba-9d5f-827fb4eb3a66
-- title:
--   Level Red: exists level Red
-- statement:
--   The Level Red construction uses the exists level Red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReductionMaxLevelUnitaryModIdeal.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReductionMaxLevelUnitaryModIdeal.lean#L82-L89

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMulMemHatId
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergTranslateUnitVectorCongrUnimodular
import Definitions.hex_28.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionMaxLevelUnitaryModIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
noncomputable section
open GlobalTheory GlobalTheory.LevelRed
open GlobalTheory.BotPairSmall.BlockIdx
variable (D : D7) (𝔪 : Ideal (𝓞 D.host.E))

theorem GlobalTheory.LevelRed.exists_levelRed : ∀ (D : D7) (𝔪 : Ideal (𝓞 D.host.E)), 𝔪 ≠ ⊥ → ∀ N : ℕ,
    ∃ ρ : ↥(intG D N) →* GL (Fin N) (𝓞 D.host.E ⧸ 𝔪), ∀ (k : ↥(intG D N)) (i j : Fin N) (b : 𝓞 D.host.E),
      ((ρ k : Matrix (Fin N) (Fin N) (𝓞 D.host.E ⧸ 𝔪)) i j = Ideal.Quotient.mk 𝔪 b ↔
        (((k : GA D N) : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) i j - inc D (b : D.host.E) ∈ hatId D 𝔪) := by sorry
