-- Prove2me | Theorems.hex_a1.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_formNonneg_dense_98af703e613f
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_formNonneg_dense_98af703e613f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:17:20.151738+00:00
-- url     : https://prove2.me/theorems/a11d528c-4363-5431-9854-e53913331b8b
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit is Psh of form Nonneg dense 98af703e613f: P2 M Ground Theory Heights  Heights Analytic Limit is Psh of form Nonneg dense 98af703e613f
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit is Psh of form Nonneg dense 98af703e613f construction uses the P2 M Ground Theory Heights  Heights Analytic Limit is Psh of form Nonneg dense 98af703e613f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepB.lean#L45-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepB.lean#L45-L72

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_formNonneg_dense_98af703e613f {P : LocPot W} {Yo : Set W} (hP : IsPotential A P)
    (hd : Dense Yo) (hn : FormNonneg A Yo P) : IsPsh A P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«isPsh_of_formNonneg_dense» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_formNonneg_dense_98af703e613f
