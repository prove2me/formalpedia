-- Prove2me | Theorems.hex_c7.hex_84.Thm_Formalism_FourierDecayAlt_P_CutBP_blockGrowthBound_apx_cutF_of_germAtPD
-- name    : Formalism.FourierDecayAlt.P.CutBP.blockGrowthBound_apx_cutF_of_germAtPD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:00:03.22028+00:00
-- url     : https://prove2.me/theorems/c78403cb-8fba-5723-a2a8-90d3b2e499dc
-- title:
--   Cut BP: block Growth Bound apx cut F of germ At PD
-- statement:
--   The Cut BP construction uses the block Growth Bound apx cut F of germ At PD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutDec.lean#L189-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutDec.lean#L189-L196

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.blockGrowthBound_apx_cutF_of_germAtPD (hA : P5.ThmPActual) (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (χ : ℝ → ℝ)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (hχ : C6.IsCut0 χ)
    (hF : B.CkOn ⊤ (B.GV P.k P.r) F) (hnn : ∀ y, 0 ≤ nn y)
    (hG : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, GermAtPD p nn (apx (D.cutF p.T.base χ F ε) n) Y K N) :
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, TBB.BlockGrowthBound p nn (apx (D.cutF p.T.base χ F ε) n) Y K N := by sorry
