-- Prove2me | Theorems.hex_58.hex_8a.Thm_P2M_GlobalTheory_DilFlat_eToEAf_int__d3d7b49596e0
-- name    : P2M_GlobalTheory_DilFlat_eToEAf_int__d3d7b49596e0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:08:56.335527+00:00
-- url     : https://prove2.me/theorems/588abc18-d144-5056-bed3-42f02bfcd5cb
-- title:
--   P2 M Global Theory Dil Flat e To EAf int  d3d7b49596e0: P2 M Global Theory Dil Flat e To EAf int  d3d7b49596e0
-- statement:
--   The P2 M Global Theory Dil Flat e To EAf int  d3d7b49596e0 construction uses the P2 M Global Theory Dil Flat e To EAf int  d3d7b49596e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilatedFlatDatumIsSBHalfTameKernel.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilatedFlatDatumIsSBHalfTameKernel.lean#L18-L19

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_c5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVecExistsUnique
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_52.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilatedFlatDatumIsSBHalfTameKernel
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.DilFlat

theorem P2M_GlobalTheory_DilFlat_eToEAf_int__d3d7b49596e0 {D : D7} (x : 𝓞 D.host.E) : eToEAf D (x : D.host.E) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by sorry

alias «GlobalTheory».«DilFlat».«eToEAf_int'» := P2M_GlobalTheory_DilFlat_eToEAf_int__d3d7b49596e0
