-- Prove2me | Theorems.hex_51.hex_2b.Thm_P2M_Formalism_L2_FormalSeriesBounds_SelfConjCharts_Kd_zero__c3100de487df
-- name    : P2M_Formalism_L2_FormalSeriesBounds_SelfConjCharts_Kd_zero__c3100de487df
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:14.585302+00:00
-- url     : https://prove2.me/theorems/512b4d79-3608-50d1-8161-b82d8ae8bf35
-- title:
--   P2 M Formalism L2 Formal Series Bounds Self Conj Charts Kd zero  c3100de487df: P2 M Formalism L2 Formal Series Bounds Self Conj Charts Kd zero  c3100de487df
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Self Conj Charts Kd zero  c3100de487df construction uses the P2 M Formalism L2 Formal Series Bounds Self Conj Charts Kd zero  c3100de487df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L23-L23

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
open MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem P2M_Formalism_L2_FormalSeriesBounds_SelfConjCharts_Kd_zero__c3100de487df (f : MvPowerSeries (Fin 2) C) : Kd 0 f := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«SelfConjCharts».«Kd».«zero'» := P2M_Formalism_L2_FormalSeriesBounds_SelfConjCharts_Kd_zero__c3100de487df
