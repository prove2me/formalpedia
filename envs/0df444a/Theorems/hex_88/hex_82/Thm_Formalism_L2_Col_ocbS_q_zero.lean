-- Prove2me | Theorems.hex_88.hex_82.Thm_Formalism_L2_Col_ocbS_q_zero
-- name    : Formalism.L2.Col.ocbS_q_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:33:41.236899+00:00
-- url     : https://prove2.me/theorems/8882c2ff-43c8-545e-8d2f-83cb0fc3db84
-- title:
--   Col: ocb S q zero
-- statement:
--   The Col construction uses the ocb S q zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L15-L17

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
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
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ocbS_q_zero (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) : ((q : ℕ) : 𝓞 E ⧸ P.asIdeal) = 0 := by sorry
