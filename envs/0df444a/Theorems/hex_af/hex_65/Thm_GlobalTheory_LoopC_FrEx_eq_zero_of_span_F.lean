-- Prove2me | Theorems.hex_af.hex_65.Thm_GlobalTheory_LoopC_FrEx_eq_zero_of_span_F
-- name    : GlobalTheory.LoopC.FrEx.eq_zero_of_span_F
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:37:11.703659+00:00
-- url     : https://prove2.me/theorems/af6563f2-408c-510e-86e8-25819bce10ef
-- title:
--   Fr Ex: eq zero of span F
-- statement:
--   The Fr Ex construction uses the eq zero of span F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardExactGramIntegralFrameClassesLe.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardExactGramIntegralFrameClassesLe.lean#L78-L85

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLeStatement
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotentStatement
import Definitions.hex_72.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC GlobalTheory.LoopC.FrEqv
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem GlobalTheory.LoopC.FrEx.eq_zero_of_span_F {x : (hS D).V} (hx : x ∈ Submodule.span D.host.E (Set.range D.sp.hypF))
    (h : ∀ a, (hS D).hT (D.sp.hypE a) x = 0) : x = 0 := by sorry
