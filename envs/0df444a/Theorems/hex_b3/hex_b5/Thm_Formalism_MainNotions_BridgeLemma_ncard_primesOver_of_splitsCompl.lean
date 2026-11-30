-- Prove2me | Theorems.hex_b3.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_ncard_primesOver_of_splitsCompl
-- name    : Formalism.MainNotions.BridgeLemma.ncard_primesOver_of_splitsCompl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:49:40.823065+00:00
-- url     : https://prove2.me/theorems/b3b5dcb8-0a53-53bd-a019-450ea18c76d2
-- title:
--   Bridge Lemma: ncard primes Over of splits Compl
-- statement:
--   The Bridge Lemma construction uses the ncard primes Over of splits Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L109-L112

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain
variable (K : Type) [Field K] [NumberField K]

theorem Formalism.MainNotions.BridgeLemma.ncard_primesOver_of_splitsCompl {g : ℕ} (hg : g.Prime) (h : SplitsCompl K g) :
    (Ideal.primesOver (Ideal.span {(g : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K := by sorry
