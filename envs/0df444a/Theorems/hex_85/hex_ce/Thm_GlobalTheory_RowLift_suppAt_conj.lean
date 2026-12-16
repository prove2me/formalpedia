-- Prove2me | Theorems.hex_85.hex_ce.Thm_GlobalTheory_RowLift_suppAt_conj
-- name    : GlobalTheory.RowLift.suppAt_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:17:28.673605+00:00
-- url     : https://prove2.me/theorems/85ced1a6-24c3-54ed-9786-1417ec466217
-- title:
--   Row Lift: supp At conj
-- statement:
--   The Row Lift construction uses the supp At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPeriodGroupPointLiftingRowGroupLocalElemen.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPeriodGroupPointLiftingRowGroupLocalElemen.lean#L22-L31

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_53.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RepresentationAtEveryPlace
import Definitions.hex_f8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFourierJacobiGroupOfLocalLatticeMatricesStatement
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemBesselGroupOfLocalLatticeMatricesStatement
import Definitions.hex_de.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPeriodGroupPointLiftingRowGroupLocalElemen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c0.hex_15.Thm_GlobalTheory_ConjAdjWeil_suppAt_conj
import Theorems.hex_4b.hex_b6.Thm_GlobalTheory_ConjSplit_suppAt_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4e.hex_d1.Thm_GlobalTheory_SplitHeckeAdj_suppAt_conj
import Theorems.hex_ac.hex_b2.Thm_GlobalTheory_SplitPlace_suppAt_conj
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowLift
open GlobalTheory.RowRep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {D : D7}

theorem GlobalTheory.RowLift.suppAt_conj {V : HSp D} {e : AE D} {y : GA D V} (h : SuppAt e V y) (δ : GA D V) : SuppAt e V (δ * y * δ⁻¹) := by sorry
