-- Prove2me | Theorems.hex_94.hex_61.Thm_GlobalTheory_VacBridge_frame_inv
-- name    : GlobalTheory.VacBridge.frame_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:32:50.094725+00:00
-- url     : https://prove2.me/theorems/9461f82b-212d-51ca-bf75-1e9b11b1787e
-- title:
--   Vac Bridge: frame inv
-- statement:
--   The Vac Bridge construction uses the frame inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumEquationsInArchimedeanDarbouxCoordinat.lean#L194-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumEquationsInArchimedeanDarbouxCoordinat.lean#L194-L211

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_68.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumEquationsInArchimedeanDarbouxCoordinat
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_d5.Thm_GlobalTheory_RealLift_KLineProof_frame_inv
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.VacBridge
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.VacBridge.frame_inv (M : Matrix α α ℂ) (A : Matrix α ι ℂ) (J : Matrix ι ι ℂ) (hJ : J * J = 1)
    (h : Aᵀ * M * A.map star = J) (hr : ∃ A' : Matrix ι α ℂ, A * A' = 1) :
    ∃ A' : Matrix ι α ℂ, A' * A = 1 ∧ A * A' = 1 := by sorry
