-- Prove2me | Theorems.hex_a8.hex_a2.Thm_GlobalTheory_ThK_SqIntMaxCpt_exists_frame
-- name    : GlobalTheory.ThK.SqIntMaxCpt.exists_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:06.261791+00:00
-- url     : https://prove2.me/theorems/a8a2265a-7c9c-5e85-bb11-ebd6618b6e49
-- title:
--   Sq Int Max Cpt: exists frame
-- statement:
--   The Sq Int Max Cpt construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactOfSkewHermitianTwist.lean#L54-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactOfSkewHermitianTwist.lean#L54-L127

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_5b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOfSkewHermitianTwist
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_IsoTorus_exists_frame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_32.hex_48.Thm_GlobalTheory_VolPairExists_exists_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SqIntMaxCpt
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped Matrix TensorProduct

theorem GlobalTheory.ThK.SqIntMaxCpt.exists_frame {n : ℕ} {M θ G : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (hθ : IsCartan M θ) {s : ℝ} (hs : s ≠ 0)
    (hG : G = (s : ℂ) • M.map star) : ∃ (ε : Fin n → Bool) (Q : GL (Fin n) ℂ),
      Q.1ᴴ * G * Q.1 = Matrix.diagonal (fun i => if ε i then 1 else -1) ∧
      ∀ k : Matrix (Fin n) (Fin n) ℂ, kᴴ * G * k = G → ((Q⁻¹).1 * k * Q.1)ᴴ * ((Q⁻¹).1 * k * Q.1) = 1 → Commute k θ := by sorry
