-- Prove2me | Theorems.hex_d1.hex_16.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_chain_len_le_of_le_sup
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.chain_len_le_of_le_sup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:08:24.559694+00:00
-- url     : https://prove2.me/theorems/d116c6f8-1799-5643-9f7c-617235ce6963
-- title:
--   Ramified Coefficient Chains: chain len le of le sup
-- statement:
--   The Ramified Coefficient Chains construction uses the chain len le of le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColChain.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColChain.lean#L45-L57

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_bb.hex_2c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColChain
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
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.chain_len_le_of_le_sup (A X Z : Submodule O M) (hAZ : A ≤ Z) (hZ : Z ≤ A ⊔ X) :
    Module.length O (↥Z ⧸ X.comap Z.subtype) ≤ Module.length O (↥A ⧸ X.comap A.subtype) := by sorry
