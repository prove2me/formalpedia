-- Prove2me | Theorems.hex_7e.hex_bc.Thm_P2M_GlobalTheory_FinPl_PutIn_HalfOff_smul_apply__f3d2e4ab90bd
-- name    : P2M_GlobalTheory_FinPl_PutIn_HalfOff_smul_apply__f3d2e4ab90bd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:48:07.550384+00:00
-- url     : https://prove2.me/theorems/7ebc0276-265c-58d0-8e15-d9124478ac99
-- title:
--   P2 M Global Theory Fin Pl Put In Half Off smul apply  f3d2e4ab90bd: P2 M Global Theory Fin Pl Put In Half Off smul apply  f3d2e4ab90bd
-- statement:
--   The P2 M Global Theory Fin Pl Put In Half Off smul apply  f3d2e4ab90bd construction uses the P2 M Global Theory Fin Pl Put In Half Off smul apply  f3d2e4ab90bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsPlaceModelCompIdempotentSplitTensor.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsPlaceModelCompIdempotentSplitTensor.lean#L16-L17

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrOfMulEqZero
import Definitions.hex_0e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfTensorOrthogonalIdempotentsStatement
import Definitions.hex_32.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelCompIdempotentSplitTensor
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PutIn GlobalTheory.FinPl.PutIn.HalfOff
variable {D : D7} {S T : HSp D}

theorem P2M_GlobalTheory_FinPl_PutIn_HalfOff_smul_apply__f3d2e4ab90bd (b : AE D) (t : WO S T) (i j) : (b • t) i j = b * t i j := by sorry

alias «GlobalTheory».«FinPl».«PutIn».«HalfOff».«smul_apply'» := P2M_GlobalTheory_FinPl_PutIn_HalfOff_smul_apply__f3d2e4ab90bd
