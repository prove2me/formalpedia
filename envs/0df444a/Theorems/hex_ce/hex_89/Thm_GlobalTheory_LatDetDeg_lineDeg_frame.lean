-- Prove2me | Theorems.hex_ce.hex_89.Thm_GlobalTheory_LatDetDeg_lineDeg_frame
-- name    : GlobalTheory.LatDetDeg.lineDeg_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:14.877907+00:00
-- url     : https://prove2.me/theorems/ce898e34-a842-57e3-8481-a2fef283d41f
-- title:
--   Lat Det Deg: line Deg frame
-- statement:
--   The Lat Det Deg construction uses the line Deg frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L195-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L195-L260

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatDetDeg
open NumberField IsDedekindDomain Module Formalism.BasicNotions GlobalTheory.FlatLine
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.LatDetDeg.lineDeg_frame (h : ReciprocityTheory.GeometryOfNumbersTheory.HermFam K (Fin n → K)) {L : Submodule (𝓞 K) (Fin n → K)} (hL : L.FG)
    {m : ℕ} {u : Fin m → Fin n → K} (hu : LinearIndependent K u)
    (hsp : Submodule.span K (Set.range u) = Submodule.span K (L : Set (Fin n → K)))
    (B : HeightOneSpectrum (𝓞 K) → Fin m → Fin n → K) (Mx : HeightOneSpectrum (𝓞 K) → Matrix (Fin m) (Fin m) K)
    (hB : ∀ 𝔓, GlobalTheory.PtDeg.LocBasis 𝔓 L (B 𝔓)) (hM : ∀ 𝔓 i, u i = ∑ j, Mx 𝔓 i j • B 𝔓 j) :
    (Function.support fun 𝔓 ↦ (vAdd 𝔓 (Mx 𝔓).det : ℝ)).Finite ∧
      lineDeg (fun σ ↦ Real.sqrt (h.gram σ u).det.re) (fun 𝔓 ↦ (vAdd 𝔓 (Mx 𝔓).det : ℝ)) =
        ReciprocityTheory.GeometryOfNumbersTheory.deg h L := by sorry
