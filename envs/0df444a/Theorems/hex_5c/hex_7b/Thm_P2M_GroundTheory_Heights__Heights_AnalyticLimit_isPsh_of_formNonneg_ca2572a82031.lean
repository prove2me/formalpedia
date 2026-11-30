-- Prove2me | Theorems.hex_5c.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_formNonneg_ca2572a82031
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_formNonneg_ca2572a82031
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:52:33.38573+00:00
-- url     : https://prove2.me/theorems/5c7bdbef-0264-5ecb-9636-15c4fa757b90
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit is Psh of form Nonneg ca2572a82031: P2 M Ground Theory Heights  Heights Analytic Limit is Psh of form Nonneg ca2572a82031
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit is Psh of form Nonneg ca2572a82031 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit is Psh of form Nonneg ca2572a82031 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListProductMass.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListProductMass.lean#L19-L45

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
import Definitions.hex_73.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListProductMass
import Definitions.hex_2e.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListProductMass
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_AnForm_M_maMeasureMono
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_c0.hex_8c.Thm_ReciprocityTheory_AnForm_M_pot_contDiffAt_two
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul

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
open ReciprocityTheory.AnForm (levi levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh mInt maMeasure isPotentialAdd
  isPotentialRsmul isPotential_ofFun isPshAdd maMeasureMono maMeasure_thm massIndep mIntegrableCont
  pot_contDiffAt_two)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_formNonneg_ca2572a82031 {A : FinHolAtlas D X} {V : Set X} (hV : interior Vᶜ = ∅)
    {P : LocPot X} (hP : IsPotential A P) (hnn : FormNonneg A V P) : IsPsh A P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«isPsh_of_formNonneg» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_formNonneg_ca2572a82031
