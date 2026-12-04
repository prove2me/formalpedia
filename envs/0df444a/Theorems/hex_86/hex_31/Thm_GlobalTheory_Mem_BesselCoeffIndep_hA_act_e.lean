-- Prove2me | Theorems.hex_86.hex_31.Thm_GlobalTheory_Mem_BesselCoeffIndep_hA_act_e
-- name    : GlobalTheory.Mem.BesselCoeffIndep.hA_act_e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:32:01.373491+00:00
-- url     : https://prove2.me/theorems/8631858c-6949-5d38-b826-e077dafc2a3c
-- title:
--   Bessel Coeff Indep: h A act e
-- statement:
--   The Bessel Coeff Indep construction uses the h A act e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ActEEqOfConjRelated.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ActEEqOfConjRelated.lean#L60-L66

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_89.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActEEqOfConjRelated
import Theorems.hex_94.hex_ec.Thm_GlobalTheory_BesselCompare_co_surj
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_cd.hex_9a.Thm_GlobalTheory_BesselCompare_hA_coeff
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_ac.hex_9d.Thm_GlobalTheory_BesselCompare_hA_sum
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.BesselCoeffIndep
open GlobalTheory.BesselCompare (hA_add hA_smul hA_sum hA_vec hA_coeff hD_swap_zero co co_surj)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.Mem.BesselCoeffIndep.hA_act_e (d : BesselDatum A B ι) {n : GA D B} (hn : n ∈ d.NSet) {l i : Fin d.ρ} (h : l ≤ i) :
    hA B (actV B n (d.e l)) (vecA B (d.f i)) = if l = i then 1 else 0 := by sorry
