-- Prove2me | Theorems.hex_9b.hex_bd.Thm_GlobalTheory_WittBoundSkew_form_mulVec
-- name    : GlobalTheory.WittBoundSkew.form_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:23:58.032512+00:00
-- url     : https://prove2.me/theorems/9bbd5803-ad71-5680-bfb6-75cb18124275
-- title:
--   Witt Bound Skew: form mul Vec
-- statement:
--   The Witt Bound Skew construction uses the form mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSignatureSum.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSignatureSum.lean#L13-L17

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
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
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.WittBoundSkew
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.WittBoundSkew.form_mulVec {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin k) ℂ) (x : Fin k → ℂ) :
    (Q *ᵥ x) ⬝ᵥ (M *ᵥ star (Q *ᵥ x)) = x ⬝ᵥ ((Qᵀ * M * Q.map star) *ᵥ star x) := by sorry
