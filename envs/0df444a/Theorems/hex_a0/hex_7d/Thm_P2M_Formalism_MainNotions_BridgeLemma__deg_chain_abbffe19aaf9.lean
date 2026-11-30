-- Prove2me | Theorems.hex_a0.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_chain_abbffe19aaf9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__deg_chain_abbffe19aaf9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:58:48.133994+00:00
-- url     : https://prove2.me/theorems/a07ddc2f-08c4-5b1d-a930-21b90c96ab40
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  deg chain abbffe19aaf9: P2 M Formalism Main Notions Bridge Lemma  deg chain abbffe19aaf9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  deg chain abbffe19aaf9 construction uses the P2 M Formalism Main Notions Bridge Lemma  deg chain abbffe19aaf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegreeL2RangeHypothesis.lean#L42-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegreeL2RangeHypothesis.lean#L42-L83

import Definitions.hex_fd.hex_75.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegIsFdegCayley
import Definitions.hex_17.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegreeL2RangeHypothesis
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory
open scoped InnerProductSpace ENNReal

theorem P2M_Formalism_MainNotions_BridgeLemma__deg_chain_abbffe19aaf9 {n : ℕ} {ε : Fin n → Bool} (D : D7) (h18 : OnePlaceEstimates.adm18 D) (h90 : OnePlaceEstimates.FormalDegreeRatioAlt D) {μ : Fin n → ℝ}
    (hμ : IsHCParam μ) (hgap : ∀ I : Finset (Fin n), AllGaps (μ + epsI I) 2)
    (hL2 : ∀ I : Finset (Fin n), IsHCParam (μ + epsI I) → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε (μ + epsI I) σ →
      ∀ v w : H, IsKFin ε σ v → IsKFin ε σ w →
        MemLp (fun g : Formalism.REAL.UJ ε => (frob (umat g) : ℂ) * coefOn σ v w g) 2 (Formalism.REAL.muG ε))
    (H0 : Type) [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (σ0 : Matrix (Fin n) (Fin n) ℂ → (H0 →L[ℂ] H0)) (hDS0 : IsDS ε μ σ0) (v0 : H0) (hv0 : v0 ≠ 0)
    (hd0 : fdegOf (Formalism.REAL.muG ε) σ0 v0 ≠ 0) :
    ∀ I : Finset (Fin n), IsHCParam (μ + epsI I) →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H), v ≠ 0 ∧ IsDS ε (μ + epsI I) σ ∧
          fdegOf (Formalism.REAL.muG ε) σ v / fdegOf (Formalism.REAL.muG ε) σ0 v0 = fdegHC (μ + epsI I) / fdegHC μ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«deg_chain» := P2M_Formalism_MainNotions_BridgeLemma__deg_chain_abbffe19aaf9
