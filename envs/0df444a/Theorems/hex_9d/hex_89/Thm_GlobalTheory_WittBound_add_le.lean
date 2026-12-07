-- Prove2me | Theorems.hex_9d.hex_89.Thm_GlobalTheory_WittBound_add_le
-- name    : GlobalTheory.WittBound.add_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:29.175554+00:00
-- url     : https://prove2.me/theorems/9d8998e8-fc89-5c51-af7a-4527401dfaaf
-- title:
--   Witt Bound: add le
-- statement:
--   The Witt Bound construction uses the add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L34-L52

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittBound
open Matrix

theorem GlobalTheory.WittBound.add_le {n r m : ℕ} {ι : Type} [Fintype ι] (M : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin r) ℂ)
    (hV : V.transpose * M * V.map star = 0) (hinj : ∀ x, V *ᵥ x = 0 → x = 0)
    (A : Matrix (Fin n) ι ℂ) (e : (Fin m → ℂ) →ₗ[ℂ] (ι → ℂ))
    (he : ∀ y, e y ⬝ᵥ ((A.transpose * M * A.map star) *ᵥ star (e y)) = 0 → y = 0) : r + m ≤ n := by sorry
