-- Prove2me | Theorems.hex_7f.hex_a0.Thm_Formalism_L2_Col_twDvd_of_intAt
-- name    : Formalism.L2.Col.twDvd_of_intAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:44:15.541691+00:00
-- url     : https://prove2.me/theorems/7fa094f7-fc49-50c9-a6fa-fb9a15a5f3ee
-- title:
--   Col: tw Dvd of int At
-- statement:
--   The Col construction uses the tw Dvd of int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L15-L40

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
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
variable {X : Fields} {P : HeightOneSpectrum (𝓞 X.E)}

theorem Formalism.L2.Col.twDvd_of_intAt (hq : (qOf P).Prime) : ∀ (D : ℕ) (b : ℤ), IntAt P ((b : X.E) / (qOf P : X.E) ^ D) → ((qOf P : ℤ) ^ D) ∣ b
  := by sorry
