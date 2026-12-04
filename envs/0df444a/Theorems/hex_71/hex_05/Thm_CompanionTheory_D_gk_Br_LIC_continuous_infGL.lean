-- Prove2me | Theorems.hex_71.hex_05.Thm_CompanionTheory_D_gk_Br_LIC_continuous_infGL
-- name    : CompanionTheory.D.gk.Br.LIC.continuous_infGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:56:03.752485+00:00
-- url     : https://prove2.me/theorems/7105d873-9dea-5e93-a735-e13cbff241f3
-- title:
--   LIC: continuous inf GL
-- statement:
--   The LIC construction uses the continuous inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/ContinuousUnits/LocInCompT.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/ContinuousUnits/LocInCompT.lean#L14-L17

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
import Definitions.hex_ce.hex_21.Def_Development_WeilBound_HeckeVectors_SmoothVectors_ContinuousUnits_LocInCompT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open GlobalTheory.CuspRep
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.Br CompanionTheory.D.gk.Br.LIC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem CompanionTheory.D.gk.Br.LIC.continuous_infGL [IsTotallyComplex E] : Continuous (infGL E a) := by sorry
