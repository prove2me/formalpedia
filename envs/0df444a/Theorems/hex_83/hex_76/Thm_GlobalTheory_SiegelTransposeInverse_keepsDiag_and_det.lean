-- Prove2me | Theorems.hex_83.hex_76.Thm_GlobalTheory_SiegelTransposeInverse_keepsDiag_and_det
-- name    : GlobalTheory.SiegelTransposeInverse.keepsDiag_and_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T21:18:18.892039+00:00
-- url     : https://prove2.me/theorems/8376b0fa-9668-5f1e-8e2f-92b3485ebd75
-- title:
--   Siegel Transpose Inverse: keeps Diag and det
-- statement:
--   The Siegel Transpose Inverse construction uses the keeps Diag and det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelParabolicConjInvTranspose.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelParabolicConjInvTranspose.lean#L48-L63

import Mathlib
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLEpsPairMem
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelParabolicConjInvTranspose
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SiegelTransposeInverse
open GlobalTheory.Doubling

theorem GlobalTheory.SiegelTransposeInverse.keepsDiag_and_det {A n ι : Type} [CommRing A] [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (e : n ⊕ n ≃ ι) (c : A →+* A) {G t : Matrix n n A} (hG : IsUnit G.det) {Y : Matrix ι ι A}
    (hY : ∀ u, Y *ᵥ pairVec e u u = pairVec e ((G⁻¹ * t.map c * G) *ᵥ u) ((G⁻¹ * t.map c * G) *ᵥ u)) :
    KeepsDiag e Y ∧ (leviMat e Y).det = c t.det := by sorry
