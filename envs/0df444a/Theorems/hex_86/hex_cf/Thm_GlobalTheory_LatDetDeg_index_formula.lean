-- Prove2me | Theorems.hex_86.hex_cf.Thm_GlobalTheory_LatDetDeg_index_formula
-- name    : GlobalTheory.LatDetDeg.index_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:54:24.605485+00:00
-- url     : https://prove2.me/theorems/86cf6d7b-71b3-5e0a-ab91-f1d67686f32f
-- title:
--   Lat Det Deg: index formula
-- statement:
--   The Lat Det Deg construction uses the index formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L42-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L42-L78

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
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

theorem GlobalTheory.LatDetDeg.index_formula {L : Submodule (𝓞 K) (Fin n → K)} (hL : L.FG) {m : ℕ} {w : Fin m → Fin n → K}
    (hw : ReciprocityTheory.GeometryOfNumbersTheory.IsFrame K L w) (B : HeightOneSpectrum (𝓞 K) → Fin m → Fin n → K)
    (Mx : HeightOneSpectrum (𝓞 K) → Matrix (Fin m) (Fin m) K) (hB : ∀ 𝔓, GlobalTheory.PtDeg.LocBasis 𝔓 L (B 𝔓))
    (hM : ∀ 𝔓 i, w i = ∑ j, Mx 𝔓 i j • B 𝔓 j) :
    (Function.support fun 𝔓 ↦ (vAdd 𝔓 (Mx 𝔓).det : ℝ)).Finite ∧
      ∑ᶠ 𝔓, (vAdd 𝔓 (Mx 𝔓).det : ℝ) * lw K 𝔓 =
        Real.log ((Submodule.span (𝓞 K) (Set.range w)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) /
          finrank ℚ K := by sorry
