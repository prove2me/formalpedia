-- Prove2me | Theorems.hex_d9.hex_a1.Thm_P2M_GlobalTheory_FlatFourierQ_unitOff_mul__f7c096f3d225
-- name    : P2M_GlobalTheory_FlatFourierQ_unitOff_mul__f7c096f3d225
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:17:45.658136+00:00
-- url     : https://prove2.me/theorems/d9a1ad97-59b5-5c64-97cc-9f1f9b490720
-- title:
--   P2 M Global Theory Flat Fourier Q unit Off mul  f7c096f3d225: P2 M Global Theory Flat Fourier Q unit Off mul  f7c096f3d225
-- statement:
--   The P2 M Global Theory Flat Fourier Q unit Off mul  f7c096f3d225 construction uses the P2 M Global Theory Flat Fourier Q unit Off mul  f7c096f3d225 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueTwistFactorEqUnitMulFlatFourier.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueTwistFactorEqUnitMulFlatFourier.lean#L17-L24

import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierFlatCharacterDatumFiniteFieldStatement
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueTwistFactorEqUnitMulFlatFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.FlatFourierQ

theorem P2M_GlobalTheory_FlatFourierQ_unitOff_mul__f7c096f3d225 {N : ℕ} {u v : ℂ} (hu : UnitOff N u) (hv : UnitOff N v) : UnitOff N (u * v) := by sorry

alias «GlobalTheory».«FlatFourierQ».«unitOff_mul'» := P2M_GlobalTheory_FlatFourierQ_unitOff_mul__f7c096f3d225
