-- Prove2me | Theorems.hex_65.hex_8a.Thm_Formalism_L2_Col_card_eq_card_quotient_pow_of_ideal_smul_eq_zero
-- name    : Formalism.L2.Col.card_eq_card_quotient_pow_of_ideal_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:32:16.048937+00:00
-- url     : https://prove2.me/theorems/658a280a-b1b5-553a-b797-a122e9aff5e1
-- title:
--   Col: card eq card quotient pow of ideal smul eq zero
-- statement:
--   The Col construction uses the card eq card quotient pow of ideal smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L22-L33

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E))

theorem Formalism.L2.Col.card_eq_card_quotient_pow_of_ideal_smul_eq_zero {M : Type} [AddCommGroup M] [Module (𝓞 E) M] [Finite M]
    (hM : ∀ p ∈ Q.asIdeal, ∀ x : M, p • x = 0) : ∃ m, Nat.card M = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ m := by sorry
