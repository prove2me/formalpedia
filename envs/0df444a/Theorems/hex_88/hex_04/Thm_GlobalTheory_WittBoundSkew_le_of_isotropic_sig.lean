-- Prove2me | Theorems.hex_88.hex_04.Thm_GlobalTheory_WittBoundSkew_le_of_isotropic_sig
-- name    : GlobalTheory.WittBoundSkew.le_of_isotropic_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:54.929409+00:00
-- url     : https://prove2.me/theorems/88041c66-6e32-5873-9045-7f6273a3baea
-- title:
--   Witt Bound Skew: le of isotropic sig
-- statement:
--   The Witt Bound Skew construction uses the le of isotropic sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSignatureSum.lean#L19-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSignatureSum.lean#L19-L56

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

theorem GlobalTheory.WittBoundSkew.le_of_isotropic_sig {n m s r : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hS : HasSig M m s)
    (Z : Matrix (Fin n) (Fin r) ℂ) (L : Matrix (Fin r) (Fin n) ℂ) (hL : L * Z = 1)
    (hZ : Zᵀ * M * Z.map star = 0) : r ≤ s := by sorry
