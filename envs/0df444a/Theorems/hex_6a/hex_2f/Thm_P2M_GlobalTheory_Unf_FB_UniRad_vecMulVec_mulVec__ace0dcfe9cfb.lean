-- Prove2me | Theorems.hex_6a.hex_2f.Thm_P2M_GlobalTheory_Unf_FB_UniRad_vecMulVec_mulVec__ace0dcfe9cfb
-- name    : P2M_GlobalTheory_Unf_FB_UniRad_vecMulVec_mulVec__ace0dcfe9cfb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:15:03.668688+00:00
-- url     : https://prove2.me/theorems/6a2f314f-84a0-59fc-bd6f-e14359df9129
-- title:
--   P2 M Global Theory Unf FB Uni Rad vec Mul Vec mul Vec  ace0dcfe9cfb: P2 M Global Theory Unf FB Uni Rad vec Mul Vec mul Vec  ace0dcfe9cfb
-- statement:
--   The P2 M Global Theory Unf FB Uni Rad vec Mul Vec mul Vec  ace0dcfe9cfb construction uses the P2 M Global Theory Unf FB Uni Rad vec Mul Vec mul Vec  ace0dcfe9cfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagUnipotentRadicalSurjectsUnitriangularCharact.lean#L124-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagUnipotentRadicalSurjectsUnitriangularCharact.lean#L124-L128

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_aa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentRadicalSurjectsUnitriangularCharact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.Unf.FB.UniRad
variable {D : D7} {σ : ℕ} (B : BesLev D σ)

theorem P2M_GlobalTheory_Unf_FB_UniRad_vecMulVec_mulVec__ace0dcfe9cfb {m k : ℕ} (w : Fin m → AE D) (r v : Fin k → AE D) (hr : r ⬝ᵥ v = 1) :
    vecMulVec w r *ᵥ v = w := by sorry

alias «GlobalTheory».«Unf».«FB».«UniRad».«vecMulVec_mulVec'» := P2M_GlobalTheory_Unf_FB_UniRad_vecMulVec_mulVec__ace0dcfe9cfb
