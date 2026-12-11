-- Prove2me | Theorems.hex_59.hex_87.Thm_GlobalTheory_CovTop_VolLow_OneMeasure_num_ge
-- name    : GlobalTheory.CovTop.VolLow.OneMeasure.num_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T22:29:03.503617+00:00
-- url     : https://prove2.me/theorems/5987d85d-c04b-54e6-b4d6-54d0ae8372bb
-- title:
--   One Measure: num ge
-- statement:
--   The One Measure construction uses the num ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeMeasureUnitaryDetOneFactorNearIdentity.lean#L311-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeMeasureUnitaryDetOneFactorNearIdentity.lean#L311-L332

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Definitions.hex_a5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceConjMemArithmeticGroup
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_97.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureDetOneFactorNearIdentityLe
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMeasureUnitaryDetOneFactorNearIdentity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolLow GlobalTheory.CovTop.VolLow.OneMeasure
open Filter Topology

theorem GlobalTheory.CovTop.VolLow.OneMeasure.num_ge (N : ℕ) (hN : 1 ≤ N) (ε K : ℝ) (hε : 0 < ε) (hK : 3 / (4 * ε) ≤ K) :
    ε ^ (N ^ 2 - 1) / (N : ℝ) ^ (N - 1) ≤
      K * (9 / 10 * ((2 : ℝ) ^ (N * (N - 1) / 2))⁻¹ * ((3 / 2 * ε) ^ (N ^ 2) / (N : ℝ) ^ (N - 1))) := by sorry
