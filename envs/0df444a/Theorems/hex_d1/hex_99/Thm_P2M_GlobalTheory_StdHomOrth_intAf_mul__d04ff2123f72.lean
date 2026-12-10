-- Prove2me | Theorems.hex_d1.hex_99.Thm_P2M_GlobalTheory_StdHomOrth_intAf_mul__d04ff2123f72
-- name    : P2M_GlobalTheory_StdHomOrth_intAf_mul__d04ff2123f72
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:59:04.797513+00:00
-- url     : https://prove2.me/theorems/d1991218-98b4-544d-90a3-fb7db2487855
-- title:
--   P2 M Global Theory Std Hom Orth int Af mul  d04ff2123f72: P2 M Global Theory Std Hom Orth int Af mul  d04ff2123f72
-- statement:
--   The P2 M Global Theory Std Hom Orth int Af mul  d04ff2123f72 construction uses the P2 M Global Theory Std Hom Orth int Af mul  d04ff2123f72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PairFiniteAdeleZeroMulPairFiniteAdeleZero.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PairFiniteAdeleZeroMulPairFiniteAdeleZero.lean#L42-L43

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairFiniteAdeleZeroMulPairFiniteAdeleZero
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
open NumberField
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdHomOrth
variable {D : D7}

theorem P2M_GlobalTheory_StdHomOrth_intAf_mul__d04ff2123f72 {a b : Af D.host.F} (ha : a ∈ intAf D.host.F) (hb : b ∈ intAf D.host.F) : a * b ∈ intAf D.host.F := by sorry

alias «GlobalTheory».«StdHomOrth».«intAf_mul'» := P2M_GlobalTheory_StdHomOrth_intAf_mul__d04ff2123f72
