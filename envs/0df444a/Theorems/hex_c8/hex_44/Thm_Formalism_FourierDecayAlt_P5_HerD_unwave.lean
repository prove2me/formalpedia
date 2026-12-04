-- Prove2me | Theorems.hex_c8.hex_44.Thm_Formalism_FourierDecayAlt_P5_HerD_unwave
-- name    : Formalism.FourierDecayAlt.P5.HerD.unwave
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:19:31.640745+00:00
-- url     : https://prove2.me/theorems/c8440743-c825-53de-b96e-1e61cf87d262
-- title:
--   Her D: unwave
-- statement:
--   The Her D construction uses the unwave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelOneSquareIntegrableGeneral.lean#L227-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelOneSquareIntegrableGeneral.lean#L227-L245

import Definitions.hex_9e.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivCombIntAllOfLevT
import Definitions.hex_04.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelOneSquareIntegrableGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P5.HerD.unwave (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (D : B.RealPlaceData P.k P.r Wp Wq) (l : Fin P.r) (Ψ : RadSp P.k P.r z z' π π')
    (hΨ : IsWaveJ P z z' π π' D l Ψ) :
    ∃ (s : ℂ) (ε : ℝ) (G : Mx P.k P.r → (Wq →L[ℂ] Wp)) (Φ : RadSp P.k P.r z z' π π')
      (Wv : Module.End ℂ (RadSp P.k P.r z z' π π')), 0 < ε ∧ JC.NiceCoef D ε G ∧ Φ ∈ lcSub P.k P.r z z' π π' ∧
      (∀ y ∈ DomR P.k P.r z z', (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) y.1 y.2 =
        resG P.k P.r (Fin.last P.r) (B.JF D G) y.1 y.2) ∧ multiplicationOperator Wv (fun c _ => fsv s (c l)) ∧ Ψ = Wv Φ := by sorry
