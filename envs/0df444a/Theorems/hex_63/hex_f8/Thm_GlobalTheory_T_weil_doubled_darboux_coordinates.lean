-- Prove2me | Theorems.hex_63.hex_f8.Thm_GlobalTheory_T_weil_doubled_darboux_coordinates
-- name    : GlobalTheory.T.weil_doubled_darboux_coordinates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:07:58.741575+00:00
-- url     : https://prove2.me/theorems/63f85e76-8def-5adb-8a60-ff215c930d55
-- title:
--   T: weil doubled darboux coordinates
-- statement:
--   The T construction uses the weil doubled darboux coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeLocalChartStatement.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeLocalChartStatement.lean#L10-L21

import Mathlib
import Definitions.hex_90.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeLocalChart
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_4d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeLocalChartStatement
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weil_doubled_darboux_coordinates : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (a b : ℕ) (JA : Matrix (Fin a) (Fin a) E) (JB : Matrix (Fin b) (Fin b) E) (ε : ℤˣ), (∀ i j, σ (JB j i) = ((ε : ℤ) : E) * JB i j) → JB.det ≠ 0 →
    ∀ (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (κ : Type) [Fintype κ]
      (dd : Darboux (symp (R := AF F) (cA σ) (-1) (incM F JA) (GlobalTheory.WeilM.dbl (incM F JB))) κ)
      (omd omd₁ : UG (cA σ) (GlobalTheory.WeilM.dbl (incM F JB)) →* Module.End ℂ ((κ → AF F) → ℂ)),
    IsSplitting (adeleClass F) ψ dd (actB (cA σ)) omd → IsContOn (adeleClass F) omd →
    IsSplitting (adeleClass F) ψ dd (actB (cA σ)) omd₁ → IsContOn (adeleClass F) omd₁ →
    ∀ l : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ, (∃ φ ∈ schA F κ, l φ ≠ 0) →
    (∀ (p : UG (cA σ) (GlobalTheory.WeilM.dbl (incM F JB))) (t : GL (Fin b) (AE F E)),
      (p.1.1 : Matrix _ _ (AE F E)) * diagCols (Fin b) = diagCols (Fin b) * t.1 → ∀ φ ∈ schA F κ, l (omd p φ) = l (omd₁ p φ)) →
    ∀ p, ∀ φ ∈ schA F κ, omd p φ = omd₁ p φ := by sorry
