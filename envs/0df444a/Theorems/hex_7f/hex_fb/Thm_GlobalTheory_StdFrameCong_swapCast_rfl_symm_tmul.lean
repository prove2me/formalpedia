-- Prove2me | Theorems.hex_7f.hex_fb.Thm_GlobalTheory_StdFrameCong_swapCast_rfl_symm_tmul
-- name    : GlobalTheory.StdFrameCong.swapCast_rfl_symm_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:20:30.398255+00:00
-- url     : https://prove2.me/theorems/7ffb5f21-91d4-57e2-be7f-994a2e0445b6
-- title:
--   Std Frame Cong: swap Cast rfl symm tmul
-- statement:
--   The Std Frame Cong construction uses the swap Cast rfl symm tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCongruenceLevelMapsIntoLatticeCongruence.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCongruenceLevelMapsIntoLatticeCongruence.lean#L14-L16

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut

theorem GlobalTheory.StdFrameCong.swapCast_rfl_symm_tmul {E : Type} [Field E] [NumberField E] {F1 : Subfield E}
    (y : E) (a : FiniteAdeleRing (𝓞 F1) F1) :
    (swapCast (rfl : F1 = F1)).symm (y ⊗ₜ[F1] a) = a ⊗ₜ[F1] y := by sorry
