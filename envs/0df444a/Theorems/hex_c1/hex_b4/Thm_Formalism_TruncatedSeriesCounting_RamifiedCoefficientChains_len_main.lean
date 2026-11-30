-- Prove2me | Theorems.hex_c1.hex_b4.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_len_main
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.len_main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:47:55.03672+00:00
-- url     : https://prove2.me/theorems/c1b4be2d-52aa-4eda-bb3b-0be9249bb52d
-- title:
--   Ramified Coefficient Chains: len main
-- statement:
--   The Ramified Coefficient Chains construction uses the len main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/SubSmulOneInjective.lean#L113-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/SubSmulOneInjective.lean#L113-L161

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

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.len_main [IsPrincipalIdealRing O] (ℓ : O) (hℓ : ℓ ≠ 0) (n : ℕ) :
    ∀ (R : Type) [AddCommGroup R] [Module O R] [Module.Free O R] [Module.Finite O R]
      (q : Module.End O R), q ^ (n + 1) = 0 →
      Module.length O (R ⧸ LinearMap.range (q - ℓ • (1 : Module.End O R))) =
        (Module.finrank O R : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) := by sorry
