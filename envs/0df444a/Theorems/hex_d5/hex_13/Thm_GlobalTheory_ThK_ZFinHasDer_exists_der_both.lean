-- Prove2me | Theorems.hex_d5.hex_13.Thm_GlobalTheory_ThK_ZFinHasDer_exists_der_both
-- name    : GlobalTheory.ThK.ZFinHasDer.exists_der_both
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:51:11.328636+00:00
-- url     : https://prove2.me/theorems/d5138ee5-0ee9-58e3-8a3b-2f82810b66c8
-- title:
--   ZFin Has Der: exists der both
-- statement:
--   The ZFin Has Der construction uses the exists der both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralRealLineSmooth.lean#L15-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralRealLineSmooth.lean#L15-L48

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralSmoothAlongRealLines
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineSmooth
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinHasDer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem GlobalTheory.ThK.ZFinHasDer.exists_der_both (hKP : GlobalTheory.ThK.KP) (hT : IsTriple B G X om om') {γ} (hγ : γ ∈ Lines σ G.W) :
    ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, ∃ Φ₁ ∈ GlobalTheory.ThK.PolData B G.M,
      (∀ y, HasDerivAt (fun t : ℝ => om (1, γ (Multiplicative.ofAdd t)) Φ y) (Φ₁ y) 0) ∧ ∀ g h,
      HasDerivAt (fun s : ℝ => theta om Φ g (h * γ (Multiplicative.ofAdd s))) (theta om Φ₁ g h) 0 := by sorry
