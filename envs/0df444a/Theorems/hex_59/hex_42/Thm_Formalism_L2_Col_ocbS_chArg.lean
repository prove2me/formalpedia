-- Prove2me | Theorems.hex_59.hex_42.Thm_Formalism_L2_Col_ocbS_chArg
-- name    : Formalism.L2.Col.ocbS_chArg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:33:44.454329+00:00
-- url     : https://prove2.me/theorems/59421236-4a15-5bc8-9931-ffa35e58b602
-- title:
--   Col: ocb S ch Arg
-- statement:
--   The Col construction uses the ocb S ch Arg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L320-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L320-L331

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Col.ocbS_chArg {n' c' n c q : ℕ} (hq0 : (q : E) ≠ 0) (y : (Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E)) :
    Loc.chArg y = (∑ i ∈ Finset.range c, ocbBEnt n' n q y (n + i) (n' + i + 1)) / (q : E) := by sorry
