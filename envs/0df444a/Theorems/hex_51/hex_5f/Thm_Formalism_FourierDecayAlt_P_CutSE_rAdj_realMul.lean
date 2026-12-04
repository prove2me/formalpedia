-- Prove2me | Theorems.hex_51.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutSE_rAdj_realMul
-- name    : Formalism.FourierDecayAlt.P.CutSE.rAdj_realMul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:49:23.423904+00:00
-- url     : https://prove2.me/theorems/515ff5b3-11d7-5122-92c3-933e74b48ed3
-- title:
--   Cut SE: r Adj real Mul
-- statement:
--   The Cut SE construction uses the r Adj real Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSCoordAdj.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSCoordAdj.lean#L18-L39

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.rAdj_realMul (μ : Measure (Mt k r)) (W : Module.End ℂ (RadSp k r z z' π π')) (m : Mx k r → ℝ)
    (hW : ∀ (Φ : RadSp k r z z' π π'), ∀ x ∈ DomR k r z z',
      (W Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 = ((m x.2 : ℝ) : ℂ) • (Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2) :
    RAdj μ (mkP W W) := by sorry
