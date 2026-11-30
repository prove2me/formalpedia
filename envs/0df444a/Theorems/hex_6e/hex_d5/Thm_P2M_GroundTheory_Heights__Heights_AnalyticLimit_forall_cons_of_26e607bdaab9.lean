-- Prove2me | Theorems.hex_6e.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_forall_cons_of_26e607bdaab9
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_forall_cons_of_26e607bdaab9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:17:20.607354+00:00
-- url     : https://prove2.me/theorems/6ed50e2a-4cd5-54e0-ade5-60ee66a4d93a
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit forall cons of 26e607bdaab9: P2 M Ground Theory Heights  Heights Analytic Limit forall cons of 26e607bdaab9
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit forall cons of 26e607bdaab9 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit forall cons of 26e607bdaab9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepB.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepB.lean#L74-L79

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_80.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepB
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_add_smul levi_zero continuousOn_levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh isPotential_ofFun)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell)
noncomputable section
variable {e : ℕ} {W : Type} [TopologicalSpace W] {A : FinHolAtlas e W}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_forall_cons_of_26e607bdaab9 {n : ℕ} {p : LocPot W → Prop} {P : LocPot W} {Φ : Fin n → LocPot W}
    (h0 : p P) (h : ∀ i, p (Φ i)) : ∀ i, p ((Fin.cons P Φ : Fin (n + 1) → LocPot W) i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«forall_cons_of» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_forall_cons_of_26e607bdaab9
