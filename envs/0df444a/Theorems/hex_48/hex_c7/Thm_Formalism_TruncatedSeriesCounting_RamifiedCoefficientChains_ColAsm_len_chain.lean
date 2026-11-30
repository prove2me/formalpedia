-- Prove2me | Theorems.hex_48.hex_c7.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ColAsm_len_chain
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.len_chain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:34:00.661325+00:00
-- url     : https://prove2.me/theorems/48c7a864-f142-404b-a2cb-c85a1a07133b
-- title:
--   Col Asm: len chain
-- statement:
--   The Col Asm construction uses the len chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColAssembly.lean#L55-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColAssembly.lean#L55-L76

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_00.hex_49.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColAssembly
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
open Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm
open Formalism.WachCohomologyFacts.PLenBound
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.len_chain (P : Submodule O M) (k : ℕ) (F : ℕ → Submodule O M) (hF0 : F 0 = ⊤)
    (hF : ∀ i < k, F (i + 1) ≤ F i) :
    Module.length O (M ⧸ P) ≤
      (∑ i ∈ Finset.range k, Module.length O (↥(F i) ⧸ (F (i + 1) ⊔ P).comap (F i).subtype)) +
        Module.length O (↥(F k) ⧸ P.comap (F k).subtype) := by sorry
