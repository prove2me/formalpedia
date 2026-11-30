-- Prove2me | Theorems.hex_5b.hex_21.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_sub_smul_one_injective
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sub_smul_one_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:34:42.764831+00:00
-- url     : https://prove2.me/theorems/5b2122a8-e6e3-4c81-a684-506c8bf9710c
-- title:
--   Ramified Coefficient Chains: sub smul one injective
-- statement:
--   The Ramified Coefficient Chains construction uses the sub smul one injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/SubSmulOneInjective.lean#L72-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/SubSmulOneInjective.lean#L72-L87

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_61.hex_25.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_SubSmulOneInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
open Module
variable {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sub_smul_one_injective {M : Type} [AddCommGroup M] [Module O M] [IsTorsionFree O M]
    (ℓ : O) (hℓ : ℓ ≠ 0) (q : Module.End O M) (n : ℕ) (hq : q ^ n = 0) :
    Function.Injective (q - ℓ • (1 : Module.End O M)) := by sorry
