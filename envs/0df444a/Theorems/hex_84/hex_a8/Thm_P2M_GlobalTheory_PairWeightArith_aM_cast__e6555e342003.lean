-- Prove2me | Theorems.hex_84.hex_a8.Thm_P2M_GlobalTheory_PairWeightArith_aM_cast__e6555e342003
-- name    : P2M_GlobalTheory_PairWeightArith_aM_cast__e6555e342003
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:07.526547+00:00
-- url     : https://prove2.me/theorems/84a8b217-fab4-50a8-bd61-5c50441c78da
-- title:
--   P2 M Global Theory Pair Weight Arith a M cast  e6555e342003: P2 M Global Theory Pair Weight Arith a M cast  e6555e342003
-- statement:
--   The P2 M Global Theory Pair Weight Arith a M cast  e6555e342003 construction uses the P2 M Global Theory Pair Weight Arith a M cast  e6555e342003 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaWeightArithmeticAtPlaceProof.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaWeightArithmeticAtPlaceProof.lean#L123-L126

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_c7.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_InfinityTypes
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_18.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.DivisionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.InfinityTypes Formalism.L2.NTheta
open GlobalTheory GlobalTheory.PairWeightArith
variable (D : D7) (i : Fin D.R.m) (τ : D.what₂.Tau)

theorem P2M_GlobalTheory_PairWeightArith_aM_cast__e6555e342003 {a : ℕ} (ha : a < qS D i τ) : (aM D i τ a : ℚ) = -dRowQ D i τ (qS D i τ - 1 - a) := by sorry

alias «GlobalTheory».«PairWeightArith».«aM_cast'» := P2M_GlobalTheory_PairWeightArith_aM_cast__e6555e342003
