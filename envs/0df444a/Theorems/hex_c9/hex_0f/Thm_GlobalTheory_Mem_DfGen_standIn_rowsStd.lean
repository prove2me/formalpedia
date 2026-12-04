-- Prove2me | Theorems.hex_c9.hex_0f.Thm_GlobalTheory_Mem_DfGen_standIn_rowsStd
-- name    : GlobalTheory.Mem.DfGen.standIn_rowsStd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:45:36.977877+00:00
-- url     : https://prove2.me/theorems/c90f0494-2b55-54e2-ab1b-29e122832571
-- title:
--   Df Gen: stand In rows Std
-- statement:
--   The Df Gen construction uses the stand In rows Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRowsPrescribedUnitaryFormsStandIns.lean#L195-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRowsPrescribedUnitaryFormsStandIns.lean#L195-L220

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_56.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandIns
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DfGen
attribute [local instance] GlobalTheory.Mem.Col2.starE

theorem GlobalTheory.Mem.DfGen.standIn_rowsStd (B : Base) (C : Cols B) (hC : SpectralModel.ColsPos C) (n : C.Tup → ℕ)
    (e0 : ∀ u, (C.mem u).P.Mt ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n C.mu0)))
    (eT : ∀ u a, (C.PTw u a).Mt ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n a)))
    (L : ∀ a, Rows.OLat B.O (B.embLL.comp B.OtoLL) (EuclideanSpace ℂ (Fin (n a))))
    (mt : B.places.Pl → C.Tup) (hmt : ∀ w, mt (B.places.conj w) = mt w) :
    StandIn (rowsStd B C hC n e0 eT L mt hmt) := by sorry
