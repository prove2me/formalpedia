-- Prove2me | Theorems.hex_7c.hex_95.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_chain_len_add
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.chain_len_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:08:20.991107+00:00
-- url     : https://prove2.me/theorems/7c95c102-f6cc-5a92-9131-067ccedea149
-- title:
--   Ramified Coefficient Chains: chain len add
-- statement:
--   The Ramified Coefficient Chains construction uses the chain len add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColChain.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColChain.lean#L11-L43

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

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.chain_len_add (X Y Z : Submodule O M) (hXY : X ≤ Y) (hYZ : Y ≤ Z) :
    Module.length O (↥Z ⧸ X.comap Z.subtype) =
      Module.length O (↥Y ⧸ X.comap Y.subtype) + Module.length O (↥Z ⧸ Y.comap Z.subtype) := by sorry
