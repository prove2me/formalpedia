-- Prove2me | Theorems.hex_65.hex_65.Thm_GlobalTheory_RunIn_sW_eq_sOf
-- name    : GlobalTheory.RunIn.sW_eq_sOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:49:20.983253+00:00
-- url     : https://prove2.me/theorems/6565069b-c6f9-55fa-b203-28341364e38e
-- title:
--   Run In: s W eq s Of
-- statement:
--   The Run In construction uses the s W eq s Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/SWEqSOf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/SWEqSOf.lean#L16-L17

import Mathlib
import Definitions.hex_9c.hex_0c.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAtExtExtAll
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
variable {D : D7}

theorem GlobalTheory.RunIn.sW_eq_sOf (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ) {j : ℕ}
    (ka wL wF : WeightFamilies.Wt D j) (T : ℕ) : (scalOfP B hinj EX p ka wL wF T).sW = sOf B hinj EX wL := by sorry
