-- Prove2me | Theorems.hex_60.hex_23.Thm_GlobalTheory_StdFrameCong_pj_latHat_eq
-- name    : GlobalTheory.StdFrameCong.pj_latHat_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:18:17.693066+00:00
-- url     : https://prove2.me/theorems/6023d767-7c4e-5b39-91f9-9b7a21bbdeac
-- title:
--   Std Frame Cong: pj lat Hat eq
-- statement:
--   The Std Frame Cong construction uses the pj lat Hat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCongruenceLevelMapsIntoLatticeCongruence.lean#L131-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCongruenceLevelMapsIntoLatticeCongruence.lean#L131-L144

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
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
variable {D : D7}

theorem GlobalTheory.StdFrameCong.pj_latHat_eq (V : HSp D) :
    Formalism.L2.Pj.latHat V = Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (L0c D V) := by sorry
