-- Prove2me | Theorems.hex_bf.hex_69.Thm_CompanionTheory_D_gk_Br_LIC_continuous_toUnits_Kinf
-- name    : CompanionTheory.D.gk.Br.LIC.continuous_toUnits_Kinf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:55:25.701743+00:00
-- url     : https://prove2.me/theorems/bf69ea13-3cde-5c2d-b6c7-f0ca2856da7e
-- title:
--   LIC: continuous to Units Kinf
-- statement:
--   The LIC construction uses the continuous to Units Kinf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/ContinuousUnits/LocInCompT.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/ContinuousUnits/LocInCompT.lean#L26-L27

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
omit [NumberField E]

theorem CompanionTheory.D.gk.Br.LIC.continuous_toUnits_Kinf : Continuous fun k : Kinf E a => (Unitary.toUnits k : GL (Fin a) (Cinf E)) := by sorry
