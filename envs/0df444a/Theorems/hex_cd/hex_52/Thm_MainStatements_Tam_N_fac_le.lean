-- Prove2me | Theorems.hex_cd.hex_52.Thm_MainStatements_Tam_N_fac_le
-- name    : MainStatements.Tam.N.fac_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:48:49.078916+00:00
-- url     : https://prove2.me/theorems/cd52f867-56ff-527d-8b3a-65284c890446
-- title:
--   N: fac le
-- statement:
--   The N construction uses the fac le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/UpperFactors/FactorUpper.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/UpperFactors/FactorUpper.lean#L12-L16

import Definitions.hex_2d.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_TubeSt
import Definitions.hex_e9.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_UpperFactors_FactorUpper
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_DetB_fac_le
import Theorems.hex_c0.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_PolynomialGrowthIntegrals_fac_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open GlobalTheory.CovTop.VolUp
open scoped ENNReal
noncomputable section
open MainStatements MainStatements.Tam MainStatements.Tam.N

theorem MainStatements.Tam.N.fac_le (r i : ℕ) (hi : i < r) : ((i.factorial : ℕ) : ℝ) ≤ (r : ℝ) ^ r := by sorry
