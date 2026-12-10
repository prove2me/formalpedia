-- Prove2me | Theorems.hex_c8.hex_46.Thm_P2M_GlobalTheory_AdForm_CongAtIdem_mt_mul__19ac891fb619
-- name    : P2M_GlobalTheory_AdForm_CongAtIdem_mt_mul__19ac891fb619
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T12:29:09.883222+00:00
-- url     : https://prove2.me/theorems/c8466704-b9be-5e94-906d-ff3aff7fc35c
-- title:
--   P2 M Global Theory Ad Form Cong At Idem mt mul  19ac891fb619: P2 M Global Theory Ad Form Cong At Idem mt mul  19ac891fb619
-- statement:
--   The P2 M Global Theory Ad Form Cong At Idem mt mul  19ac891fb619 construction uses the P2 M Global Theory Ad Form Cong At Idem mt mul  19ac891fb619 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdAtToEAfOfIsIdemSum.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdAtToEAfOfIsIdemSum.lean#L130-L133

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_5c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubIdempotentSmulMemLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_f4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtToEAfOfIsIdemSum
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.CongAtIdem
variable {D : D7}

theorem P2M_GlobalTheory_AdForm_CongAtIdem_mt_mul__19ac891fb619 (V : HSp D) (x y : GA D V) :
    Formalism.L2.Theta.mt V (x * y) = Formalism.L2.Theta.mt V x * Formalism.L2.Theta.mt V y := by sorry

alias «GlobalTheory».«AdForm».«CongAtIdem».«mt_mul'» := P2M_GlobalTheory_AdForm_CongAtIdem_mt_mul__19ac891fb619
