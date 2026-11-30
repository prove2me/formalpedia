-- Prove2me | Theorems.hex_53.hex_8d.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ColAsm_sub_gen
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.sub_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:48:23.873594+00:00
-- url     : https://prove2.me/theorems/538d5d52-0262-4768-903f-76796c77cd5a
-- title:
--   Col Asm: sub gen
-- statement:
--   The Col Asm construction uses the sub gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColAssembly.lean#L121-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColAssembly.lean#L121-L140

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

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.sub_gen [IsDomain O] [IsPrincipalIdealRing O] [Module.Free O M] [Module.Finite O M]
    (a : O) (e : ℕ) (F P : Submodule O M) (hF : ∀ x ∈ F, a ^ e • x ∈ P) :
    Module.length O (↥F ⧸ P.comap F.subtype) ≤
      ((Module.finrank O M * e : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
