-- Prove2me | Theorems.hex_af.hex_c2.Thm_Formalism_FourierDecayAlt_P5_HerB_pair_lim
-- name    : Formalism.FourierDecayAlt.P5.HerB.pair_lim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:49:47.576393+00:00
-- url     : https://prove2.me/theorems/afc2ff06-570d-5ffb-9cf2-a302a61837f5
-- title:
--   Her B: pair lim
-- statement:
--   The Her B construction uses the pair lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoIntUv.lean#L74-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoIntUv.lean#L74-L126

import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P5.HerB.pair_lim (φ ψ aφ bφ a'ψ b'ψ : α → (Wq →L[ℂ] Wp)) (F D D' : ℕ → α → ℂ) (M : ℝ)
    (hFm : ∀ n, AEStronglyMeasurable (F n) μ) (hDm : ∀ n, AEStronglyMeasurable (D n) μ)
    (hD'm : ∀ n, AEStronglyMeasurable (D' n) μ)
    (hF : ∀ n x, ‖F n x‖ ≤ 1) (hD : ∀ n x, ‖D n x‖ ≤ M) (hD' : ∀ n x, ‖D' n x‖ ≤ M)
    (hl : ∀ x, ∀ᶠ n in atTop, F n x = 1 ∧ D n x = 0 ∧ D' n x = 0)
    (h1 : Integrable (fun x => B.hsInner (aφ x) (ψ x)) μ) (h2 : Integrable (fun x => B.hsInner (φ x) (a'ψ x)) μ)
    (h3 : Integrable (fun x => B.hsInner (bφ x) (ψ x)) μ) (h4 : Integrable (fun x => B.hsInner (φ x) (b'ψ x)) μ)
    (heq : ∀ n, ∫ x, B.hsInner (F n x • aφ x + D n x • bφ x) (F n x • ψ x) ∂μ =
      ∫ x, B.hsInner (F n x • φ x) (F n x • a'ψ x + D' n x • b'ψ x) ∂μ) :
    ∫ x, B.hsInner (aφ x) (ψ x) ∂μ = ∫ x, B.hsInner (φ x) (a'ψ x) ∂μ := by sorry
