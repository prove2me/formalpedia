-- Prove2me | Theorems.hex_c6.hex_94.Thm_GlobalTheory_HilbertSamuel_Data_MulBound_of_field
-- name    : GlobalTheory.HilbertSamuel.Data.MulBound.of_field
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:25:15.086538+00:00
-- url     : https://prove2.me/theorems/c6946595-2316-5df8-9543-5351b8631c69
-- title:
--   Mul Bound: of field
-- statement:
--   The Mul Bound construction uses the of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtOfNotIsReal.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtOfNotIsReal.lean#L50-L64

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_16.hex_16.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt
import Definitions.hex_9f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtOfNotIsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ChowHt GlobalTheory.HermTools
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Data
variable {X : Data F} {β : (F →+* ℂ) → ℝ}

theorem GlobalTheory.HilbertSamuel.Data.MulBound.of_field (h : X.MulBound β) {j : ℕ} (hj : j < X.T) (σ : F →+* ℂ) (u : Fin X.N → F) (f : X.V j)
    (g : X.V (j + 1)) (e : (g : X.Sec (j + 1)) = X.mulW j u f) :
    (X.nm (j + 1)).nrm σ g ≤ Real.sqrt (β σ) * frameNorm (X.A σ) (fun k => σ (u k)) * (X.nm j).nrm σ f := by sorry
