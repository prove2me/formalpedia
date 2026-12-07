-- Prove2me | Theorems.hex_6b.hex_4a.Thm_GlobalTheory_ThK_SqIntMaxCpt_exists_unitary_sign
-- name    : GlobalTheory.ThK.SqIntMaxCpt.exists_unitary_sign
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:17.590728+00:00
-- url     : https://prove2.me/theorems/6b4a1c42-ba84-5b28-a243-b4de1fab23ad
-- title:
--   Sq Int Max Cpt: exists unitary sign
-- statement:
--   The Sq Int Max Cpt construction uses the exists unitary sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactOfSkewHermitianTwist.lean#L33-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactOfSkewHermitianTwist.lean#L33-L52

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_5b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOfSkewHermitianTwist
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

theorem GlobalTheory.ThK.SqIntMaxCpt.exists_unitary_sign {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (h2 : H * H = 1) :
    ∃ (ε : Fin n → Bool) (U : GL (Fin n) ℂ), U.1ᴴ * U.1 = 1 ∧
      U.1ᴴ * H * U.1 = Matrix.diagonal fun i => if ε i then 1 else -1 := by sorry
