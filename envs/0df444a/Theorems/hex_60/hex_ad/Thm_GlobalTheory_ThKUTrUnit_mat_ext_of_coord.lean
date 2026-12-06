-- Prove2me | Theorems.hex_60.hex_ad.Thm_GlobalTheory_ThKUTrUnit_mat_ext_of_coord
-- name    : GlobalTheory.ThKUTrUnit.mat_ext_of_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:11:14.354695+00:00
-- url     : https://prove2.me/theorems/60ad79ac-15a2-5376-a293-a2d8ef9174d5
-- title:
--   Th KUTr Unit: mat ext of coord
-- statement:
--   The Th KUTr Unit construction uses the mat ext of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L36-L45

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_a4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitary
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrUnit
open Matrix

theorem GlobalTheory.ThKUTrUnit.mat_ext_of_coord {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {R : Type} [CommRing R]
    (Φ : AE F E ≃+* (InfinitePlace F → ℂ) × R) {n : ℕ} (M N : Matrix (Fin n) (Fin n) (AE F E))
    (hre : ∀ w, M.map (fun z => (Φ z).1 w) = N.map (fun z => (Φ z).1 w))
    (hfi : M.map (fun z => (Φ z).2) = N.map (fun z => (Φ z).2)) : M = N := by sorry
