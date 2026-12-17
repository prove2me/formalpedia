-- Prove2me | Theorems.hex_cf.hex_e9.Thm_GlobalTheory_RowVal_movedAt_big
-- name    : GlobalTheory.RowVal.movedAt_big
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:24:56.272635+00:00
-- url     : https://prove2.me/theorems/cfe90473-6e94-5644-9178-9ce11ced36b2
-- title:
--   Row Val: moved At big
-- statement:
--   The Row Val construction uses the moved At big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MovedVectorsAreCombinationsOfVacuaOfLargeDepth.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MovedVectorsAreCombinationsOfVacuaOfLargeDepth.lean#L27-L43

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_3d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovedFiniteDatumEqHeisenbergCombinationVacuumStatement
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowMovedVacuumEqUnitMulChosenStatement
import Definitions.hex_7c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsColumnUnitVacuaFamilyMovedStatement
import Definitions.hex_e3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovedVectorsAreCombinationsOfVacuaOfLargeDepth
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowVal

theorem GlobalTheory.RowVal.movedAt_big : Big fun ch => MovedAt ch := by sorry
