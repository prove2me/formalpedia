-- Prove2me | Theorems.hex_c3.hex_08.Thm_GlobalTheory_RootExch_CoefInt_continuous_psiN
-- name    : GlobalTheory.RootExch.CoefInt.continuous_psiN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:12:48.597482+00:00
-- url     : https://prove2.me/theorems/c308d65e-5ef8-58f0-b04f-292ff91b28ef
-- title:
--   Coef Int: continuous psi N
-- statement:
--   The Coef Int construction uses the continuous psi N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffIntegrableContinuousOf.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffIntegrableContinuousOf.lean#L14-L23

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_27.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffIntegrableContinuousOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.CoefInt
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.RootExch.CoefInt.continuous_psiN (d : BesselDatum A B ι) {ψ : AddChar (AF D.host.F) ℂ} (hψ : Continuous ψ) :
    Continuous (d.psiN ψ) := by sorry
