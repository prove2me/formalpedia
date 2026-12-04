-- Prove2me | Theorems.hex_5c.hex_b7.Thm_GlobalTheory_RootExch_suppAt_of_mem_ExGe
-- name    : GlobalTheory.RootExch.suppAt_of_mem_ExGe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:59:06.017748+00:00
-- url     : https://prove2.me/theorems/5cb7b3cc-961c-5134-892e-94067601352c
-- title:
--   Root Exch: supp At of mem Ex Ge
-- statement:
--   The Root Exch construction uses the supp At of mem Ex Ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselDatumAuxiliaryVectorOrthogonalImage.lean#L168-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselDatumAuxiliaryVectorOrthogonalImage.lean#L168-L171

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_BesselCompare_cA_inc
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.RootExch.suppAt_of_mem_ExGe {d : BesselDatum A B ι} {ε : AE D} {p} {g : GA D B} (hg : g ∈ ExGe d ε p) :
    SuppAt ε B g := by sorry
