-- Prove2me | Theorems.hex_b7.hex_46.Thm_P2M_GlobalTheory_AdForm_RdTrans_finM_inf__6aaa6cada990
-- name    : P2M_GlobalTheory_AdForm_RdTrans_finM_inf__6aaa6cada990
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:02:36.200453+00:00
-- url     : https://prove2.me/theorems/b7461ec3-6137-5cc1-bc22-2a3e433ee869
-- title:
--   P2 M Global Theory Ad Form Rd Trans fin M inf  6aaa6cada990: P2 M Global Theory Ad Form Rd Trans fin M inf  6aaa6cada990
-- statement:
--   The P2 M Global Theory Ad Form Rd Trans fin M inf  6aaa6cada990 construction uses the P2 M Global Theory Ad Form Rd Trans fin M inf  6aaa6cada990 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChartScalarFormAdelicPointEqClassTransport.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChartScalarFormAdelicPointEqClassTransport.lean#L19-L21

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_24.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarFormsOnChartsOfTrueColumnTuple
import Definitions.hex_36.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorsOnCharts
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalAdelicPointOfUnitaryBaseSpace
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralDefiniteQuotientEqClassSum
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Definitions.hex_95.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicUnitaryLiftOfChartBasePoint
import Definitions.hex_3a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartScalarFormAdelicPointEqClassTransport
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.RdTrans

theorem P2M_GlobalTheory_AdForm_RdTrans_finM_inf__6aaa6cada990 {D : D7} (V : HSp D) {n : ℕ} (hn : V.rank = n) (k : GA D V) (hk : k ∈ GinfC V) : finM V hn k = 1 := by sorry

alias «GlobalTheory».«AdForm».«RdTrans».«finM_inf'» := P2M_GlobalTheory_AdForm_RdTrans_finM_inf__6aaa6cada990
