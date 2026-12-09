-- Prove2me | Theorems.hex_b1.hex_c9.Thm_Formalism_L2_Col_twAn_single_int
-- name    : Formalism.L2.Col.twAn_single_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:11:53.238352+00:00
-- url     : https://prove2.me/theorems/b1c92fd8-6e35-5ee5-a79f-f7a6b757c3cf
-- title:
--   Col: tw An single int
-- statement:
--   The Col construction uses the tw An single int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L18-L24

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.twAn_single_int {N : ℕ} (s : Fin N) (l : Fin N) : IntAt P ((Pi.single s (1 : E) : Sp E N) l) := by sorry
